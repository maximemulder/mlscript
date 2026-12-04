package hkmc2.ctml.core.subtyping

import scala.collection.mutable

import hkmc2.ctml.config.config
import hkmc2.ctml.core.structural.SyntaxDag
import hkmc2.ctml.core.var_.freshVarPosition
import hkmc2.ctml.types.*
import hkmc2.utils.Identity

/** Check the subtype premise of excluded middle or non-contradiction for an optional merge. */
private[core] def checkComplement(sub: Type, sup: Type)(using ctx: SubContext): Boolean =
  checkSubtypeResult(sub, sup, complement = true) == SubtypeCheck.Proven

/** Completed optional proof queries from sibling branches within a single search session. */
private[subtyping] class OptionalChecks(session: SearchSession):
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

  /** Ordered class and variable declarations, compared when sibling bounds differ. */
  private lazy val declarations = mutable.HashMap.empty[Identity[List[SubClause]], Int]

  /** Intern a scope by its most recent clause and the preceding scope's index. */
  private val extensions = mutable.HashMap.empty[(Clause, Int), Int]

  /** Index only the prefix preceding an already known scope, starting at its oldest clause. */
  private def scope(clauses: List[SubClause], declarationsOnly: Boolean = false): Int =
    val index = if declarationsOnly then declarations else scopes
    var rest = clauses
    var pending = List.empty[List[SubClause]]
    while rest.nonEmpty && !index.contains(Identity(rest)) do
      pending = rest :: pending
      rest = rest.tail
    var parent = index.getOrElse(Identity(rest), 0)
    for prefix <- pending do
      /** Intern the next clause in the selected chain. */
      def append(clause: Clause): Unit =
        parent = extensions.getOrElseUpdate((clause, parent), extensions.size + 1)
      prefix.head match
        case c: ClassDecl => append(Clause.Class(c))
        case TypeVarDecl(v, kind, origin, level) =>
          append(Clause.Decl(Identity(v), kind, origin.map(Identity(_)), level))
        case Bound(v, dir, t, kind) =>
          if !declarationsOnly then append(Clause.Limit(Identity(v), dir, syntax.index(t), kind))
      index.update(Identity(prefix), parent)
    parent

  /** Inputs that must agree even when a sibling uses different bounds or trail entries. */
  private case class Goal(sub: Int, sup: Int, hypotheses: Identity[Hypotheses],
      level: Int, bounded: Boolean)

  /** The complete incoming state, excluding the operation counters. */
  private case class Key(goal: Goal, scope: Int, trail: SubtypingTrail)

  /** Completed answer and its logical cost. Unbounded queries have a separate key and cost
   *  zero on replay, so the exponential cost of an unshared search need never be represented. */
  private case class Saved(key: Key, result: SubtypeCheck, cost: Long, reads: Option[CheckReads])

  /** The exact cache retains all completed eligible executions. */
  private val completed = mutable.HashMap.empty[Key, Saved]

  /** Only the latest eligible execution is considered after an exact miss. */
  private lazy val latest = mutable.HashMap.empty[Goal, Saved]

  /** Bound syntax includes variable provenance. Memoize by persistent clause list and lookup. */
  private lazy val projections =
    mutable.HashMap.empty[(Identity[List[SubClause]], BoundQuery), List[(BoundKind, Int)]]

  /** Preserve the individual contributions in order, including an empty lookup. */
  private def projection(clauses: List[SubClause], query: BoundQuery): List[(BoundKind, Int)] =
    projections.getOrElseUpdate((Identity(clauses), query),
      query.parts(clauses).map(b => (b.kind, syntax.index(b.type_))).toList)

  /** Require equality of every consulted input before returning an answer across states. */
  private def validates(saved: Saved, key: Key, ctx: SubContext): Boolean = saved.reads.exists: reads =>
    (key.scope == saved.key.scope ||
      (scope(reads.scope, declarationsOnly = true) == scope(ctx.clauses, declarationsOnly = true) &&
        reads.matchesBounds(q => projection(reads.scope, q) == projection(ctx.clauses, q)))) &&
      (key.trail == saved.key.trail || reads.matchesTrail(key.trail))

  /** Number of optional queries answered from the table. */
  var hits = 0

  /** Number of distinct completed queries retained. */
  def size: Int = completed.size

  /** Preserve the local optional budget across a hit, including charges from nested hits.
   *  A smaller remaining budget may cut search partway through, so run that query normally. */
  def check(sub: Type, sup: Type)(using ctx: SubContext): SubtypeCheck =
    val budget = ctx.trail.checking.getOrElse(CheckingBudget())
    val goal = Goal(syntax.index(sub), syntax.index(sup), Identity(ctx.hypotheses), ctx.level,
      budget.limit.isDefined)
    val key = Key(goal, scope(ctx.clauses), ctx.trail.copy(checking = None, search = None))

    /** A nested hit must supply reads to a parent collecting its own dependencies. */
    def usable(saved: Saved): Boolean =
      budget.limit.forall(limit => saved.cost <= limit - budget.steps) &&
        (session.activeReads.isEmpty || saved.reads.isDefined)

    val hit = completed.get(key).filter(usable).orElse:
      if config.replayValidatedChecks then
        latest.get(goal).filter(saved => usable(saved) && validates(saved, key, ctx))
      else None
    hit match
      case Some(saved) =>
        session.activeReads.foreach(parent => saved.reads.foreach(parent.inherit))
        budget.steps += saved.cost
        hits += 1
        saved.result
      case _ =>
        val steps = budget.steps
        val cuts = session.cuts
        val incomplete = session.inconclusiveEvents
        val fresh = freshVarPosition
        val active = if ctx.trail.checking.nonEmpty then ctx
          else ctx.mapTrail(_.copy(checking = Some(budget)))
        val parent = session.activeReads
        val reads = Option.when(config.replayValidatedChecks)(CheckReads(ctx.clauses, key.trail))
        session.activeReads = reads
        try
          val result = runSubtypeCheck(sub, sup)(using active)
          // A completed query may hide a nested cut. Replaying an allocating query would also
          // skip changes to the name supply observed by later branches.
          if result != SubtypeCheck.Inconclusive && cuts == session.cuts &&
              incomplete == session.inconclusiveEvents && fresh == freshVarPosition then
            val cost = if budget.limit.isDefined then budget.steps - steps else 0L
            val saved = Saved(key, result, cost, reads)
            completed.update(key, saved)
            if reads.isDefined then latest.update(goal, saved)
          result
        finally
          session.activeReads = parent
          parent.foreach(outer => reads.foreach(outer.inherit))
