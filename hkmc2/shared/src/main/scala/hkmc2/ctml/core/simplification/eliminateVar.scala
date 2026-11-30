package hkmc2.ctml.core.simplification

import hkmc2.ctml.config.debugInlineVar
import hkmc2.ctml.core.makeJointType
import hkmc2.ctml.core.clauses.*
import hkmc2.ctml.core.context.*
import hkmc2.ctml.core.structural.*
import hkmc2.ctml.core.subtyping.*
import hkmc2.ctml.core.type_.impls.substitute.substitute
import hkmc2.ctml.core.type_.impls.getVarPolarities.getVarPolarities
import hkmc2.ctml.core.validation.validateInferenceState
import hkmc2.ctml.types.*

/** Recover interval endpoints recorded on other variables before choosing the witness.
 *  In Y ≥ X ∨ T, the direct occurrence gives X ≤ Y and leaves the observation Y ≥ T.
 *  Dually, Y ≤ X ∧ T supplies Y ≤ X. */
private[simplification] def tryEliminateVar(
  type_ : Type,
  var_ : TypeVar,
  outs: SubClauses,
)(using ctx: SubContext): Option[(Type, SubClauses)] =
  projectVariable(type_, var_, outs, type_.getVarPolarities(var_), recover = true)

/** Choose one private witness for the result and all residual inequalities. For the least
 *  witness, lowering X must decrease the result and the left of each residual inequality and
 *  increase its right. The greatest witness is dual. Equal endpoints allow either variance.
 *  A recovered direct occurrence already contributes to the interval, so only its siblings
 *  contribute to the variance test. */
private[simplification] def projectVariable(
  type_ : Type,
  var_ : TypeVar,
  outs: SubClauses,
  observations: Polarities,
  recover: Boolean,
)(using ctx: SubContext): Option[(Type, SubClauses)] =
  assert(outs.hasVar(var_) && !outs.hasEffectiveBounds)
  val full = ctx.extend(outs)
  val remaining = outs.removeTypeVar(var_).mapBounds: b =>
    b.type_ match
      case TUniv(x, body) => leastIdentityInstance(x, body).fold(b)(t => b.copy(type_ = t))
      case _ => b
  val (lower, upper, occurrences) = projectionBounds(var_, remaining, recover)(using full)
  val uses = occurrences.foldLeft(observations)((all, ref) => Polarities.join(all, ref._2))
  val preferred = if observations != Polarities.empty then observations else uses
  val greatest = preferred.negative && !preferred.positive ||
    !preferred.positive && lower.hasVar(var_)
  val pol = if greatest then Polarity.Negative else Polarity.Positive
  val favored = if greatest then upper else lower
  val witness = independentSeed(favored, var_, pol)
  val mixed = uses.contains(!pol)
  // Equality of the original endpoints forces X to equal the chosen endpoint only if the
  // witness is that endpoint itself. A proper recursive seed need not be unique.
  val forced = mixed && !favored.hasVar(var_) &&
    (sameTypeSyntax(lower, upper) || knownSubtype(upper, lower)(using full))
  if !forced && observations.contains(!pol) then return None

  // Rewrite dependent bounds using only the facts shared by both states. Two simultaneous
  // rewrites must not each justify discarding an obligation by looking up the other.
  val independent = remaining.filterBounds(b => !b.type_.hasVar(var_))
  val rewriting = ctx.extend(independent).overrideVarBounds(var_, witness, witness)
  if mixed && !forced then
    // A retained inequality whose variance opposes the result may already follow from
    // propagation. Every old solution must imply that inequality at the proposed witness.
    val unfavorable = occurrences.iterator.collect { case (b, ps) if ps.contains(!pol) => b }
    if !unfavorable.forall(b => boundHolds(TVar(b.var_), b.dir,
        b.type_.substitute(var_, witness))(using full)) then return None
  val projected = remaining.mapBounds: b =>
    if !b.type_.hasVar(var_) then b
    else
      val rewritten = b.inline(var_)(using rewriting)
      rewritten.copy(type_ = normalizeRecursiveBound(b.var_, b.dir, rewritten.type_))
  projectOwnedBounds(var_, witness, pol, outs, projected, rewriting).map: residual =>
    val resultScope = ctx.extend(residual).overrideVarBounds(var_, witness, witness)
    val result = if type_.hasVar(var_) then
      type_.inline(var_)(using resultScope, NoInlineVars.empty)
    else type_
    debugInlineVar(var_, witness, type_, result)(using full)
    validateInferenceState(s"eliminating ${var_}", result, residual)
    (result, residual)

/** Collect the interval owned by X, together with the variance of every occurrence still
 *  observable outside it. Recovered direct occurrences contribute additional interval endpoints. */
private def projectionBounds(var_ : TypeVar, remaining: SubClauses, recover: Boolean)
    (using ctx: SubContext): (Type, Type, List[(Bound, Polarities)]) =
  var lower = normalizeRecursiveBound(var_, Direction.Super, var_.lowerBound)
  var upper = normalizeRecursiveBound(var_, Direction.Sub, var_.upperBound)
  val occurrences = List.newBuilder[(Bound, Polarities)]
  for b <- remaining.assertedBounds do
    val pol = b.dir.leftPol
    val direct = recover && b.type_.getDeps(pol).direct.contains(PolarVar(var_, pol))
    val nested = if direct then b.type_.removeDirectVar(var_, pol) else b.type_
    val uses = nested.getVarPolarities(var_, pol)
    if uses != Polarities.empty then occurrences += ((b, uses))
    if direct then
      b.dir match
        case Direction.Sub => lower = makeJointType(JointMode.Union, TVar(b.var_), lower)
        case Direction.Super => upper = makeJointType(JointMode.Inter, TVar(b.var_), upper)
  (lower, upper, occurrences.result())

/** Every old solution is above an independent component of its lower bound, including the
 *  body of a guard; the upper-bound case is dual. For recursive bounds this gives a candidate
 *  witness. The original recursive requirements must still hold at that candidate. */
private def independentSeed(bound: Type, var_ : TypeVar, pol: Polarity): Type =
  if !bound.hasVar(var_) then return bound
  val mode = pol.dir.jointMode
  bound.exactComponents(mode).flatMap:
    case t if !t.hasVar(var_) => Some(t)
    case TConstrained(body, _) if pol == Polarity.Positive && !body.hasVar(var_) => Some(body)
    case TNeg(TConstrained(TNeg(body), _)) if pol == Polarity.Negative && !body.hasVar(var_) =>
      Some(body)
    case _ => None
  .foldRight(getExtremalType(pol.dir))(makeJointType(mode, _, _))

/** Check or emit the obligations of the eliminated variable itself. For A ≤ X ≤ B and
 *  witness A, A ≤ B must survive unless the remaining facts already prove it. A recursive
 *  requirement whose truth at the candidate does not follow by variance needs that proof. */
private def projectOwnedBounds(var_ : TypeVar, witness: Type, pol: Polarity, outs: SubClauses,
    projected: SubClauses, rewriting: SubContext)(using ctx: SubContext): Option[SubClauses] =
  var residual = projected
  val owned = outs.varAssertedBounds(var_).iterator
  while owned.hasNext do
    val b = owned.next()
    val rhs = normalizeRecursiveBound(var_, b.dir, b.type_)
    val recursive = rhs.hasVar(var_)
    if b.dir != pol.dir || recursive then
      val endpoint = if recursive then rhs.inline(var_)(using rewriting, NoInlineVars.empty)
        else rhs
      if !boundHolds(witness, b.dir, endpoint)(using ctx.extend(residual)) then
        if recursive && (b.dir == pol.dir || rhs.getVarPolarities(var_).positive) then return None
        intervalBound(Constraint(witness, b.dir, endpoint))(using ctx.extend(residual)) match
          case Some(extra) => residual = residual.concat(SubClauses.single(extra))
          case None => return None
  Some(residual)

/** Prove an endpoint comparison using the orientation of the original bound. */
private def boundHolds(owner: Type, dir: Direction, rhs: Type)(using ctx: SubContext): Boolean =
  val (sub, sup) = if dir == Direction.Sub then (owner, rhs) else (rhs, owner)
  knownSubtype(sub, sup)

/** Defer recording an interval on a rigid alias while a flexible dependency has a lower
 *  (dually upper) bound with structure to substitute first. If the next level opens the alias
 *  with that field still abstract, it can prematurely choose an empty type. */
private def intervalBound(c: Constraint)(using SubContext): Option[Bound] =
  def ready(owner: TypeVar, dir: Direction, t: Type): Boolean =
    owner.isFlex || !t.getVars.filter(_.isFlex).exists: x =>
      val endpoint = x.bound(dir)
      endpoint != getExtremalType(dir) && !endpoint.isInstanceOf[TVar]
  (c.left, c.right) match
    case (TVar(v), t) if ready(v, c.dir, t) =>
      Some(Bound(v, c.dir, t.removeDirectVar(v, c.dir.leftPol), BoundKind.Asserted))
    case (t, TVar(v)) if ready(v, !c.dir, t) =>
      Some(Bound(v, !c.dir, t.removeDirectVar(v, c.dir.rightPol), BoundKind.Asserted))
    case _ => None
