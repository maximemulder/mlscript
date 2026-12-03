package hkmc2.ctml.core.subtyping

import scala.collection.mutable

import hkmc2.ctml.config.config
import hkmc2.ctml.core.structural.SyntaxDag
import hkmc2.ctml.core.var_.freshVarPosition
import hkmc2.ctml.types.*
import hkmc2.utils.Identity

/** Check the subtype premise of excluded middle or non-contradiction for an optional merge. */
private[core] def checkComplement(sub: Type, sup: Type)(using ctx: SubContext): Boolean =
  ctx.trail.search match
    case Some(session) if config.shareComplementChecks && !config.debug.enabled =>
      session.complements.check(sub, sup)
    case _ => checkSubtype(sub, sup)

/** Completed Boolean answers from sibling branches within a single search session. */
private[core] class ComplementChecks(session: SearchSession):
  /** Literal syntax IDs retain provenance even for equally named quantified variables. */
  private val syntax = SyntaxDag.forSearch()

  /** The immutable clauses in their lookup order. Variable identity keeps declaration and
   *  extrusion origins distinct even when the type language compares them by name. */
  private enum Clause:
    /** A class and its parent. */
    case Class(decl: ClassDecl)
    /** A variable declaration with its kind, original variable and level. */
    case Decl(variable: Identity[TypeVar], kind: TypeVarKind,
        origin: Option[Identity[TypeVar]], level: Int)
    /** An asserted or effective bound in one direction. */
    case Limit(variable: Identity[TypeVar], dir: Direction, typeId: Int, kind: BoundKind)

  /** Sibling contexts frequently extend the same tail of the clause list. */
  private val scopes = mutable.HashMap.empty[Identity[List[SubClause]], Int]

  /** Intern a scope by its most recent clause and the preceding scope's index. */
  private val extensions = mutable.HashMap.empty[(Clause, Int), Int]

  /** Index only the prefix preceding an already known scope, starting at its oldest clause. */
  private def scope(clauses: List[SubClause]): Int =
    var rest = clauses
    var pending = List.empty[List[SubClause]]
    while rest.nonEmpty && !scopes.contains(Identity(rest)) do
      pending = rest :: pending
      rest = rest.tail
    var parent = scopes.getOrElse(Identity(rest), 0)
    for prefix <- pending do
      val clause = prefix.head match
        case c: ClassDecl => Clause.Class(c)
        case TypeVarDecl(v, kind, origin, level) =>
          Clause.Decl(Identity(v), kind, origin.map(Identity(_)), level)
        case Bound(v, dir, t, kind) => Clause.Limit(Identity(v), dir, syntax.index(t), kind)
      parent = extensions.getOrElseUpdate((clause, parent), extensions.size + 1)
      scopes.update(Identity(prefix), parent)
    parent

  /** Replay uses the same hypotheses, declarations, and path-dependent variable rules. */
  private case class Goal(sub: Int, sup: Int, scope: Int, hypotheses: Identity[Hypotheses],
      level: Int, trail: SubtypingTrail, bounded: Boolean)

  /** Completed answer and its logical cost. Unbounded queries have a separate key and cost
   *  zero on replay, so the exponential cost of an unshared search need never be represented. */
  private val completed = mutable.HashMap.empty[Goal, (Boolean, Long)]

  /** Number of complement queries answered from the table. */
  var hits = 0

  /** Number of distinct completed queries retained. */
  def size: Int = completed.size

  /** Preserve the local optional budget across a hit, including charges from nested hits.
   *  A smaller remaining budget may cut search partway through, so run that query normally. */
  def check(sub: Type, sup: Type)(using ctx: SubContext): Boolean =
    val budget = ctx.trail.checking.getOrElse(CheckingBudget())
    val key = Goal(syntax.index(sub), syntax.index(sup), scope(ctx.clauses),
      Identity(ctx.hypotheses), ctx.level, ctx.trail.copy(checking = None, search = None),
      budget.limit.isDefined)
    completed.get(key) match
      case Some((proven, cost)) if budget.limit.forall(limit => cost <= limit - budget.steps) =>
        budget.steps += cost
        hits += 1
        proven
      case _ =>
        val steps = budget.steps
        val cuts = session.cuts
        val incomplete = session.inconclusiveEvents
        val fresh = freshVarPosition
        val active = if ctx.trail.checking.nonEmpty then ctx
          else ctx.mapTrail(_.copy(checking = Some(budget)))
        val result = checkSubtypeResult(sub, sup)(using active)
        // A returned Boolean may hide a nested cut. Replaying an allocating query would also
        // skip changes to the name supply observed by later branches.
        if result != SubtypeCheck.Inconclusive && cuts == session.cuts &&
            incomplete == session.inconclusiveEvents && fresh == freshVarPosition then
          val cost = if budget.limit.isDefined then budget.steps - steps else 0L
          completed.update(key, (result == SubtypeCheck.Proven, cost))
        result == SubtypeCheck.Proven
