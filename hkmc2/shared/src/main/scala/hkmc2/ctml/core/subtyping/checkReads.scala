package hkmc2.ctml.core.subtyping

import hkmc2.ctml.core.clauses.*
import hkmc2.ctml.types.*

/** A directional bound lookup, including one that finds no bounds. */
private[subtyping] case class BoundQuery(variable: TypeVar, dir: Direction, asserted: Boolean):
  /** Ordered clauses that can contribute to this lookup beneath an additional scope prefix. */
  def parts(scope: List[SubClause]): Iterator[Bound] =
    if asserted then scope.varAssertedBounds(variable).iterator.filter(_.dir == dir)
    else scope.effectiveBoundParts(variable, dir)

/** The membership sets to which a descendant trail can only add entries. */
private[subtyping] enum TrailTable:
  case Judgments, Instances, Retries

  /** Select the same membership relation for execution and validation. */
  def entries(trail: SubtypingTrail): Set[(Type, Type)] = this match
    case Judgments => trail.judgments
    case Instances => trail.instances
    case Retries => trail.retryBounds

/** Inputs consulted by an optional check and its descendants. The check can run under added
 *  clauses and trail entries. Only observations that depend on its incoming state constrain
 *  replay. Comparing ordered bound contributions also preserves lookups beneath added bounds. */
private[ctml] class CheckReads private[subtyping](val scope: List[SubClause],
    private val trail: SubtypingTrail):
  /** Effective and asserted lookups have different stopping conditions. */
  private var bounds = Set.empty[BoundQuery]

  /** A scan or transformation of arbitrary clauses can depend on the entire scope. */
  private var exactScope = false

  /** Membership observations whose answers were inherited from the entry trail. */
  private var members = Set.empty[(TrailTable, (Type, Type))]

  /** Provenance keys whose previous representative, including absence, came from the entry. */
  private var previous = Set.empty[ProvenanceKey]

  /** Record the query even when the variable has no matching bound. */
  def readBound(variable: TypeVar, dir: Direction, asserted: Boolean): Unit =
    bounds += BoundQuery(variable, dir, asserted)

  /** Require the exact cache's full scope comparison for an untracked clause access. */
  def requireExactScope(): Unit = exactScope = true

  /** A positive answer supplied by a local insertion is independent of the incoming set. */
  private[subtyping] def readMember(table: TrailTable, pair: (Type, Type), found: Boolean): Unit =
    if !found || table.entries(trail).contains(pair) then members += ((table, pair))

  /** A local overwrite can supply a different representative at the same key. */
  private[subtyping] def readPrevious(key: ProvenanceKey, found: Option[(Type, Type)]): Unit =
    if found == trail.provenanceKeys.get(key) then previous += key

  /** A child supplies its dependencies whether it executed or replayed. Recheck which trail
   *  entries came from this parent, since the child may have started with local writes. */
  private[subtyping] def inherit(child: CheckReads): Unit =
    exactScope ||= child.exactScope
    bounds ++= child.bounds
    child.members.foreach: (table, pair) =>
      readMember(table, pair, table.entries(child.trail).contains(pair))
    child.previous.foreach(key => readPrevious(key, child.trail.provenanceKeys.get(key)))

  /** Validate bound reads after the cache has established declaration and class equality. */
  private[subtyping] def matchesBounds(sameParts: BoundQuery => Boolean): Boolean =
    !exactScope && bounds.forall(sameParts)

  /** Roots, binder flow, and proof modes affect search independently of the keyed lookups. */
  private[subtyping] def matchesTrail(candidate: SubtypingTrail): Boolean =
    trail.roots == candidate.roots && trail.flow == candidate.flow &&
      trail.checkingGuardLink == candidate.checkingGuardLink &&
      trail.observedFamilies == candidate.observedFamilies &&
      members.forall((table, pair) =>
        table.entries(trail).contains(pair) == table.entries(candidate).contains(pair)) &&
      previous.forall(key => trail.provenanceKeys.get(key) == candidate.provenanceKeys.get(key))
