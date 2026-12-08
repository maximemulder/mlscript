package hkmc2.ctml.core.inference

import hkmc2.ctml.config.*
import hkmc2.ctml.core.clauses.*
import hkmc2.ctml.core.context.*
import hkmc2.ctml.core.combine.*
import hkmc2.ctml.core.structural.{getVars, hasVar, sameTypeSyntax}
import hkmc2.ctml.core.subtyping.*
import hkmc2.ctml.types.*
import hkmc2.ctml.utils.*
import hkmc2.ctml.core.var_.declInferVar

def inferSeq(expr: Expr, ins: SubClauses)(using ctx: TypeContext): (Type, SubClauses) =
  ctx.seq(infer(expr), ins)

/** Infer and close a top-level expression, sharing resource accounting across its solver calls. */
def inferTopLevel(expr: Expr)(using ctx: TypeContext): (Type, SubClauses) =
  withSearchSession(active =>
    val type_ = ctx.copy(sub = active).withInferLevel(returnsInferredLambda = false): innerCtx =>
      infer(expr)(using innerCtx)
    (type_, SubClauses.empty)
  )(using ctx.sub)

/** Infer the type of an expression. */
def infer(expr: Expr)(using ctx: TypeContext): (Type, SubClauses) =
  inferWithDebug(inferImpl)(expr)

/** A curried or explicit application can use the universal returned by its callee directly.
 *  For an application with a private result R and sole bound P ≤ R, choose the witness R = P
 *  when no other bound mentions R. Every obligation on the argument stays in scope. */
private def inferCallee(expr: Expr)(using TypeContext): (Type, SubClauses) =
  val inferred = infer(expr)
  (expr, inferred) match
    case (_: EApp, (TVar(r), clauses)) =>
      clauses.varAssertedBounds(r) match
        case List(Bound(_, Direction.Super, poly: TUniv, _)) if
          !clauses.iterator.typeVarClauses(r).exists {
            case b: Bound => b.type_.hasVar(r)
            case _ => false
          } => (poly, clauses.removeTypeVar(r))
        case _ => inferred
    case _ => inferred

/** Implementation of `constrainSub`. */
def inferImpl(expr: Expr)(using ctx: TypeContext): (Type, SubClauses) =
  expr match
    case EUnit =>
      (TClass(ClassVar("Unit")), SubClauses.empty)

    // Variable.
    case var_ : EVar =>
      (ctx.getVarType(var_.variable), SubClauses.empty)

    // Tuple introduction.
    case tuple: ETuple =>
      val (leftType,  leftClauses)  = infer(tuple.left)
      val (rightType, rightClauses) = inferSeq(tuple.right, leftClauses)
      (TTuple(leftType, rightType), rightClauses)

    // The unused component is unrestricted, but the input must still be a product.
    case ETupleProj(tuple, isFirst) =>
      val (tupleType, tupleClauses) = infer(tuple)
      val result = ctx.sub.declInferVar()
      val resultType = TVar(result.var_)
      val product = if isFirst then TTuple(resultType, TTop) else TTuple(TTop, resultType)
      val clauses = typingSubtypeSeq(tupleType, product,
        tupleClauses.concat(result.asSubClauses))
      (resultType, clauses)

    // Record fields are evaluated in order, preserving every initializer obligation.
    case ERecord(tag, fields) =>
      fields.foldLeft((TClass(tag): Type, SubClauses.empty)):
        case ((recordType, clauses), (name, value)) =>
          val (fieldType, fieldClauses) = inferSeq(value, clauses)
          (TJointType(JointMode.Inter, recordType, TField(name, fieldType)), fieldClauses)

    case EProj(record, field) =>
      val (recordType, recordClauses) = infer(record)
      val result = ctx.sub.declInferVar()
      val resultType = TVar(result.var_)
      val clauses = typingSubtypeSeq(recordType, TField(field, resultType),
        recordClauses.concat(result.asSubClauses))
      (resultType, clauses)

    // Lambda abstraction.
    case lam: ELam =>
      // A directly nested lambda packages its body obligations around its own arrow. A name,
      // application or ascription can instead supply a type with a conditional result.
      val returnsInferredLambda = lam.body.isInstanceOf[ELam]
      val type_ = ctx.withInferLevel(returnsInferredLambda): innerCtx =>
        val (paramType, paramClauses, bodyCtx) = lam.param match
          case Some(param) =>
            val paramDecl = innerCtx.sub.declInferVar()
            val paramType = TVar(paramDecl.var_)
            val clauses = param.annotation.fold(paramDecl.asSubClauses): annotation =>
              typingSubtypeSeq(paramType, annotation, paramDecl.asSubClauses)(using innerCtx)
            val bodyCtx = innerCtx.extendSub(clauses)
              .extendTerm(TermVarDecl(param.variable, paramType))
            (paramType, clauses, bodyCtx)
          case None =>
            (TClass(ClassVar("Unit")), SubClauses.empty, innerCtx)
        val (bodyType, bodyClauses) = infer(lam.body)(using bodyCtx)
        (TLam(paramType, bodyType), paramClauses.concat(bodyClauses))
      // A parameter's fresh variable permits branch refinements. Its inferred domain must still
      // accept every value promised by the annotation, rather than just an inferred subset of it.
      val clauses = lam.param.flatMap(_.annotation).fold(SubClauses.empty): annotation =>
        typingSubtype(type_, TLam(annotation, TTop))
      val exported = (lam.param, lam.body) match
        case (Some(LambdaParam(_, None)), nested: ELam) => widenCurriedDomain(type_, nested)
        case _ => type_
      (exported, clauses)

    // Lambda application.
    case app: EApp =>
      inferApplication(app, None)

    // Explicit instantiation constrains the selected guards, retaining their output obligations.
    case ETypeApp(expr, arguments) =>
      val (type_, clauses) = inferCallee(expr)
      val instance = instantiateExplicit(type_, arguments)(using ctx.sub.extend(clauses))
      ctx.sub.seq(payInstanceGuards(instance), clauses)

    case EAscr(app: EApp, expected) =>
      inferApplication(app, Some(expected))

    // Type ascription.
    case ascr: EAscr =>
      val (inferType, inferClauses) = infer(ascr.expr)
      val constrainClauses = typingSubtypeSeq(inferType, ascr.type_, inferClauses)
      (ascr.type_, constrainClauses)

    // Match.
    case match_ : EMatch =>
      inferMatch(match_)

/** For an ascribed call to ∀X. {guards} ⇒ D(X) → X, try the expected type as X.
 *  The instantiated arrow must accept the argument under all the original guards. A wider
 *  expected type may require a smaller witness, so ordinary synthesis remains an alternative. */
private def inferApplication(app: EApp, expected: Option[Type])
    (using ctx: TypeContext): (Type, SubClauses) =
  val (callee, calleeClauses) = inferCallee(app.lam)
  val (argument, clauses) = inferSeq(app.arg, calleeClauses)
  ctx.sub.seq(checkApplication(callee, argument, expected, ctx.sub), clauses)

/** Choose the application result under the obligations already inferred for its operands. */
private def checkApplication(callee: Type, argument: Type, expected: Option[Type],
    caller: SubContext)
    (using ctx: SubContext): (Type, SubClauses) =
  /** Leave the result open for argument inference to constrain. */
  def synthesize(): (Type, SubClauses) =
    val result = ctx.declInferVar()
    val ret = TVar(result.var_)
    (ret, subtypeSeq(callee, TLam(argument, ret), result.asSubClauses))

  expected match
    case None => synthesize()
    case Some(target) =>
      // An open operand can need a smaller instance once the caller supplies its argument.
      lazy val incoming = caller.typeVarDecls.iterator.filter(_.kind == TypeVarKind.Flex)
        .map(_.var_).toSet
      val instance = expectedResultInstance(callee, target).filterNot: chosen =>
        List(chosen, argument, target).exists(_.getVars.exists(incoming))
      val outs = withAlternative(instance.map { chosen =>
        val (arrow, paid) = payInstanceGuards(chosen)
        arrow match
          case TLam(domain, result) if sameTypeSyntax(result, target) &&
              projectsDomain(argument, domain)(using ctx.extend(paid)) => paid
          case _ => subtypeSeq(arrow, TLam(argument, target), paid)
      }.filterNot { obligations =>
        // A rigid alias or an existing bound can also lead search back to a caller variable.
        obligations.assertedBounds.exists(b => incoming(b.var_) || b.type_.getVars.exists(incoming))
      }):
        val (ret, bounds) = synthesize()
        subtypeSeq(ret, target, bounds)
      (target, outs)

/** An argument with the required domain as a conjunct can supply it by intersection
 *  elimination. Follow only exact rigid aliases. A shared or cyclic alias needs one visit. */
private def projectsDomain(argument: Type, domain: Type)(using SubContext): Boolean =
  val seen = scala.collection.mutable.Set.empty[TypeVar]
  /** Inspect the intersection without opening any quantified or guarded alternatives. */
  @scala.annotation.tailrec
  def visit(pending: List[Type], projected: Boolean): Boolean = pending match
    case Nil => false
    case head :: rest if projected && sameTypeSyntax(head, domain) => true
    case TJointType(JointMode.Inter, left, right) :: rest => visit(left :: right :: rest, true)
    case TVar(v) :: rest if v.isRigid && seen.add(v) && v.hasEqualBounds =>
      visit(v.upperBound :: rest, projected)
    case _ :: rest => visit(rest, projected)
  visit(List(argument), false)

/** Discharge the instantiated guards in the same order for explicit and inferred witnesses. */
private def payInstanceGuards(instance: Type)(using SubContext): (Type, SubClauses) =
  val (body, guards) = instance.getConstrainedComponents
  val outs = guards.reverse.foldLeft(SubClauses.empty)((outs, guard) =>
    subtypeConstraintSeq(guard, outs))
  (body, outs)

/** Infer the type of a match expression.
 *
 *  A match with an else branch types each branch under the bound of the scrutinee by the pattern
 *  or by its negation, and joins the clauses of the two branches (see `joinBounds`). A match
 *  without an else branch must be exhaustive: the scrutinee is bounded by the pattern in the
 *  enclosing context, under which the then branch alone is typed (the paper's `I-IfThen`). The
 *  missing else branch is dead, so typing it as a branch that bounds the scrutinee by `⊥` and
 *  joining it with the then branch only adds the solutions where the scrutinee is `⊥`, which are
 *  vacuous for a parameter, while its guard `{α ≤ ⊥} ⟹ ⊥` would be nested in the joined bound of
 *  every variable of the then branch, and these bounds in the guards of every enclosing join. */
def inferMatch(match_ : EMatch)(using ctx: TypeContext): (Type, SubClauses) =
  // Infer the type and bounds of the scrutinee.
  val (scrutineeType, scrutineeClauses) = infer(match_.scrutinee)
  if !config.arbitraryPatterns && !match_.pattern.isPattern then
    throw TypeError(Some(s"Pattern ${match_.pattern} is not a supported runtime pattern."))

  match_.else_ match
    case Some(else_) =>
      ctx.seq(inferMatchBranches(scrutineeType, match_.pattern, match_.then_, else_),
        scrutineeClauses)
    case None =>
      val patternClauses = typingSubtypeSeq(scrutineeType, match_.pattern, scrutineeClauses)
      inferSeq(match_.then_, patternClauses)

/** Infer both branches in a context containing the scrutinee's generated declarations and bounds.
 *  This scope matters for a computed scrutinee: its result variable is declared by inference of
 *  the scrutinee rather than by an enclosing parameter or UCS binding. */
private def inferMatchBranches(scrutineeType: Type, pattern: Type, then_ : Expr, else_ : Expr)
  (using ctx: TypeContext): (Type, SubClauses) =
  val matchVarDecl = ctx.sub.declInferVar()
  val matchType = TVar(matchVarDecl.var_)
  val matchCtx = ctx.extendSub(matchVarDecl)
  val clauses =
    given TypeContext = matchCtx
    val patternClauses = typingSubtype(scrutineeType, pattern)
    val (bodyType, bodyClauses) = inferSeq(then_, patternClauses)
    val realBodyClauses = typingSubtypeSeq(bodyType, matchType, bodyClauses)
    val elsePatternClauses = typingSubtype(scrutineeType, TNeg(pattern))
    val (elseType, elseClauses) = inferSeq(else_, elsePatternClauses)
    val realElseClauses = typingSubtypeSeq(elseType, matchType, elseClauses)
    SubClauses(matchCtx.sub.joinBounds(realBodyClauses, realElseClauses))
  (matchType, SubClauses.single(matchVarDecl).concat(clauses))

def typingSubtype(sub: Type, sup: Type)(using ctx: TypeContext) =
  subtype(sub, sup)(using ctx.sub)

def typingSubtypeSeq(sub: Type, sup: Type, ins: SubClauses)(using ctx: TypeContext) =
  subtypeSeq(sub, sup, ins)(using ctx.sub)
