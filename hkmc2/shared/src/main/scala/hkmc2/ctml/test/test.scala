package hkmc2.ctml.test

import scala.collection.mutable.Set as MutSet
import sourcecode.{FileName,Line}

import hkmc2.Diagnostic.Source
import hkmc2.ErrorReport
import hkmc2.Raise
import hkmc2.ctml.config.config
import hkmc2.ctml.core.*
import hkmc2.ctml.core.context.*
import hkmc2.ctml.core.inference.*
import hkmc2.ctml.core.subtyping.*
import hkmc2.ctml.core.type_.impls.*
import hkmc2.ctml.core.var_.*
import hkmc2.ctml.parser.*
import hkmc2.ctml.types.*
import hkmc2.ctml.types.given
import hkmc2.ctml.utils.*
import hkmc2.semantics.Term

/** Start each diff-test worksheet with the same search budget and deterministic counters. */
def resetTestConfig(): Unit =
  hkmc2.ctml.config.resetConfig()
  config.searchSteps = Some(20000)
  config.reportSearchCost = true

/** A block can override the operation limit and, optionally, the optional-query limit. */
case class TestBudget(search: Int, check: Option[Int])

/** Read the positive call limits of a `:ctml-budget` directive. */
def parseTestBudget(arguments: String): TestBudget =
  val words = arguments.split("//", 2).head.trim.split("\\s+").toList
  /** Both limits count solver calls. */
  def limit(word: String): Int = word.toIntOption.filter(_ > 0).getOrElse:
    throw IllegalArgumentException(s"Expected a positive solver-call limit, got '$word'")
  words match
    case search :: Nil => TestBudget(limit(search), None)
    case search :: check :: Nil => TestBudget(limit(search), Some(limit(check)))
    case _ => throw IllegalArgumentException("Expected :ctml-budget <search limit> [<check limit>]")

/** Run a CTML test on an input term. */
def test(
  term: Term,
  scope: Scope,
  ctx: TypeContext,
  import_ : Boolean,
  parseOnly: Boolean,
  budget: Option[TestBudget],
  outputter: (String) => Unit,
  raiser: Raise,
): (Scope, TypeContext) =
  // Do not output results in import files (such as the CTML prelude).
  val output = if !import_
    then (message: String) => outputter(message.stripLineEnd)
    else (_: String) => ()

  val raise = (ln: Line, fn: FileName) ?=> (source: Source, message: String) =>
    raiser(ErrorReport(List((message, None)), source = source))

  val tester = Tester(scope, ctx, output, raise)
  val search = config.searchSteps
  val check = config.checkSteps
  try
    if !import_ then
      budget.foreach: limits =>
        config.searchSteps = Some(limits.search)
        limits.check.foreach(n => config.checkSteps = Some(n))
    tester.test(term, parseOnly)
  finally
    config.searchSteps = search
    config.checkSteps = check
  (tester.scope, tester.ctx)

class Tester(
  var scope: Scope,
  var ctx: TypeContext,
  output: (String) => Unit,
  raise: (Line, FileName) ?=> (Source, String) => Unit,
  prettyCtx: PrettyContext = PrettyContext()
):
  /** Run a CTML test on an input term. */
  def test(term: Term, parseOnly: Boolean): Unit =
    // Assign global CTML debug output function.
    config.output = output

    // Try to parse the input term.
    val stmts = try
      parseTermStmts(term)(using scope)
    catch
      case error: ParseError =>
        raise(Source.Parsing, error.getMessage())
        return

    // Keep declarations in scope only when the typing context can track them too.
    if parseOnly then
      output("CTML translation succeeded.")
      return

    for stmt <- stmts if !stmt.isInstanceOf[StmtClosedClass] do
      scope = updateScope(stmt, scope)

    try
      for stmt <- stmts do
        testStatement(stmt)
        stmt match
          case _: StmtClosedClass => scope = updateScope(stmt, scope)
          case _ =>
    catch
      case error: TypeError =>
        raise(Source.Typing, error.prettify(prettyCtx).getMessage())
        // output(getStackTraceString(error))
      case error: SearchInconclusive =>
        raise(Source.Typing, error.getMessage())
      case error: Throwable =>
        output(getStackTraceString(error))
        throw error

  /** Test a statement */
  def testStatement(stmt: Stmt): Unit =
    stmt match
      case StmtClosedClass(family, variants) =>
        testStatement(family)
        variants.foreach(testStatement)
      case StmtClassDecl(declaration, constructor) =>
        this.ctx = this.ctx.mapSub(_.extend(declaration))
        constructor.foreach: ctor =>
          if ctor.nominal then this.testExprDecl(ctor.variable, ctor.signature(declaration))
          else this.testExprVar(ctor.variable, ctor.expression(ClassVar(declaration.name)))
      case StmtTypeDecl(name, kind) =>
        this.testTypeDecl(name, kind)
      case StmtTypeVar(name, type_) =>
        this.testTypeVar(name, type_)
      case StmtExprDecl(name, type_) =>
        this.testExprDecl(name, type_)
      case StmtExprVar(variable, expr) =>
        this.testExprVar(variable, expr)
      case StmtExpr(expr) =>
        this.testExpr(expr)
      case StmtTypeRel(rel, left, right) =>
        this.testTypeRel(rel, left, right)

  /** Add a type variable to the context. */
  def testTypeDecl(name: String, kind: TypeVarKind) =
    this.ctx = this.ctx.mapSub(_.declTypeVar(TypeVar(name), kind))

  /** Add a type alias to the context. */
  def testTypeVar(name: String, type_ : Type) =
    this.output(s"${name} = ${type_.prettify(prettyCtx)}")
    val var_ = TypeVar(name)
    this.ctx = this.ctx.extendSub(
      TypeVarDecl(var_, TypeVarKind.Rigid, None, 0),
      Bound(var_, Direction.Sub,   type_, BoundKind.Asserted),
      Bound(var_, Direction.Super, type_, BoundKind.Asserted),
    )

  /** Add an expression variable to the context. */
  def testExprDecl(variable: TermVar, type_ : Type) =
    this.output(s"${variable.name}: ${type_.prettify(prettyCtx)}")
    this.ctx = this.ctx.extendTerm(TermVarDecl(variable, type_))

  /** Infer an immutable definition and add it to the context for subsequent statements. */
  def testExprVar(variable: TermVar, expr: Expr): Unit =
    val (type_, outs) = inferExpression(expr)
    this.output(s"${variable.name}: ${type_.prettify(prettyCtx)}")
    if config.debug.output then
      this.outputClauses(outs)
    this.ctx = this.ctx.extendTerm(TermVarDecl(variable, type_))

  /** Test an expression type inference. */
  def testExpr(expr: Expr) =
    val (type_, outs) = inferExpression(expr)
    if config.debug.output then
      this.outputClauses(outs)
    this.outputType(type_)

  /** Infer a test expression, optionally recording time separately from type-size counting. */
  private def inferExpression(expr: Expr): (Type, SubClauses) =
    if !config.profileInfer then return inferTopLevel(expr)(using this.ctx)
    val start = System.nanoTime()
    try
      val result = inferTopLevel(expr)(using this.ctx)
      val millis = (System.nanoTime() - start).toDouble / 1000000
      this.output(s"@ctml-infer ok $millis ${typeSize(result._1)}")
      result
    catch
      case error: TypeError =>
        val millis = (System.nanoTime() - start).toDouble / 1000000
        this.output(s"@ctml-infer failed $millis 0")
        throw error
      case error: SearchInconclusive =>
        val millis = (System.nanoTime() - start).toDouble / 1000000
        this.output(s"@ctml-infer inconclusive $millis 0")
        throw error

  /** Count type-tree occurrences, including the types in constraint guards. */
  private def typeSize(type_ : Type): Int = 1 + type_.components.map(typeSize).sum

  /** Test the relation between two types. */
  def testTypeRel(rel: TypeRel, left: Type, right: Type) =
    val outs = withSearchSession(active => rel match
      case TypeRel.Sub => subtype(left, right)(using active)
      case TypeRel.Sup => subtype(right, left)(using active)
      case TypeRel.Eq => testTypeEquivalence(left, right)(using active)
      case TypeRel.Ne => testTypeIncomparability(left, right)(using active)
    )(using this.ctx.sub)

    if config.debug.output then
      this.outputClauses(outs)
    this.output("OK")

  /** Test equivalence between two types. */
  def testTypeEquivalence(left: Type, right: Type)(using SubContext): SubClauses =
    try
      val subClauses = subtype(left, right)
      val supClauses = subtypeSeq(right, left, subClauses)
      supClauses
    catch
      case error: TypeError =>
        error.addStep(TypeEquivalenceJudgment(left, right))
        throw error

  /** Test incomparability between two types. */
  def testTypeIncomparability(left: Type, right: Type)(using SubContext): SubClauses =
    if !checkEqual(left, right) then
      val error = TypeError()
      error.addStep(TypeIncomparabilityJudgment(left, right))
      throw error

    SubClauses.empty

  /** Output the inferred type. */
  def outputType(type_ : Type) =
    this.output(type_.prettify(this.prettyCtx).show)

  /** Output the generated type bounds if there are some. */
  def outputClauses(clauses: SubClauses) =
    if clauses != SubClauses.empty then
      this.output(clauses.prettify(this.prettyCtx).show)
