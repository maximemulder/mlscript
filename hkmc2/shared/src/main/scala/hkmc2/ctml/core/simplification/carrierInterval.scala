package hkmc2.ctml.core.simplification

import java.util.IdentityHashMap

import hkmc2.ctml.core.context.*
import hkmc2.ctml.core.structural.*
import hkmc2.ctml.core.subtyping.{carrierSubstitutionFits, exactComponents}
import hkmc2.ctml.core.type_.impls.getVarPolarities.getVarPolarities
import hkmc2.ctml.core.type_.impls.substitute.substitute
import hkmc2.ctml.types.*

/** The pre-fixed points shared by several lower guards are those of their union. */
private def generator(scheme: Type): Option[(TypeVar, Type)] = scheme match
  case TUniv(x, guarded) =>
    val (body, guards) = guarded.getConstrainedComponents
    if body != TVar(x) || guards.isEmpty then None
    else
      val lowers = guards.flatMap(_.boundOf(x, Direction.Super))
      if lowers.size != guards.size then None
      else Some((x, lowers.reduceLeft(TJointType(JointMode.Union, _, _))))
  case _ => None

/** One layer of a positive carrier D, including a rigid alias with equal bounds.
 *  If F(D) ≤ D, monotonicity gives F(F(D)) ≤ F(D), so F(D) is itself a pre-fixed
 *  point. Instantiating D there proves D ≤ F(D). */
private[core] def positiveCarrierLayer(carrier: Type)(using SubContext): Option[Type] =
  val definition = carrier match
    case TVar(v) if v.isRigid && v.hasEqualBounds => v.lowerBound
    case other => other
  generator(definition).collect:
    case (x, layer) if !layer.getVarPolarities(x).negative &&
        carrierSubstitutionFits(List(layer), x, carrier) => layer.substitute(x, carrier)

/** Check a structural value against a recursive carrier or its rigid alias. For C = ∀X.(F(X) ≤ X) ⇒ X
 *  with monotone F, F(C) ≤ C: every pre-fixed X contains C, hence F(C) ≤ F(X) ≤ X.
 *  This permits checking a list by following its concrete fields against one unfolding. */
private[simplification] def fitsCarrier(source: Type, target: Type)(using ctx: SubContext): Boolean =
  lazy val expansions = IdentityHashMap[Type, Option[Type]]()

  /** Reuse one unfolding for every tail of the same finite list. */
  def unfold(carrier: Type): Option[Type] =
    expansions.computeIfAbsent(carrier, positiveCarrierLayer(_))

  // A projected interval may have both a carrier and structural observations as upper bounds.
  if !target.exactComponents(JointMode.Inter).exists:
    case t: TUniv => unfold(t).isDefined
    case t @ TVar(v) => v.isRigid && v.hasEqualBounds && unfold(t).isDefined
    case _ => false
  then return false
  var fuel = 1024

  /** Compare finite constructors. If l is itself μG, its instance at h suffices as soon as
   *  G(h) ≤ F(h) ≤ h. Otherwise compare l itself against the unfolding F(h). */
  def included(l: Type, h: Type): Boolean =
    fuel -= 1
    if fuel <= 0 then false
    else if l == TBot || h == TTop || sameTypeSyntax(l, h) then true
    else (l, h) match
      case (l @ TJointType(JointMode.Inter, _, _), _) if
          l.exactComponents(JointMode.Inter).exists(sameTypeSyntax(_, h)) => true
      case (_, _: TUniv | TVar(_)) if unfold(h).isDefined =>
        val layer = unfold(h).get
        generator(l).exists((x, g) => included(g.substitute(x, h), layer)) || included(l, layer)
      case (_, TVar(v)) if v.isRigid && v.hasEqualBounds => included(l, v.lowerBound)
      case (TVar(v), _) => included(v.upperBound, h)
      case (TJointType(JointMode.Union, a, b), _) => included(a, h) && included(b, h)
      case (_, TJointType(JointMode.Inter, a, b)) => included(l, a) && included(l, b)
      case (_, TJointType(JointMode.Union, a, b)) => included(l, a) || included(l, b)
      case (TJointType(JointMode.Inter, a, b), _) => included(a, h) || included(b, h)
      case (TField(k, v), TField(m, w)) => k == m && included(v, w)
      case (TTuple(a, b), TTuple(x, y)) => included(a, x) && included(b, y)
      case (TLam(a, b), TLam(x, y)) => included(x, a) && included(b, y)
      case _ => false
  included(source, target)
