package hkmc2.ctml.core.simplification

import hkmc2.ctml.core.isSubClass
import hkmc2.ctml.core.structural.sameTypeSyntax
import hkmc2.ctml.core.subtyping.areDisjointConstructors
import hkmc2.ctml.core.type_.impls.substitute.substitute
import hkmc2.ctml.types.*

/** Simplify ∀X,Y. {X ≤ U, L ≤ Y} ⇒ X → Y when U has a nominal cover D and R is below L.
 *  Each arm A of D must pay both guards with X = A and Y = R. Under the guards, X ≤ D and R ≤ Y
 *  give the reverse inclusion by arrow variance. See Simplification.coupledArrow? in CTMLCore. */
private[simplification] def coupledArrow(univ: TUniv)
    (using ctx: SubContext, noInline: NoInlineVars): Option[TLam] = univ match
  case TUniv(outer, TUniv(inner, TConstrained(TConstrained(TLam(TVar(x), TVar(y)), h), g)))
      if outer != inner && ((x == outer && y == inner) || (x == inner && y == outer)) &&
        !noInline.contains(x) && !noInline.contains(y) =>
    /** The upper and lower bounds may appear in either order or inequality orientation. */
    def fromBounds(upper: Constraint, lower: Constraint): Option[TLam] =
      for
        domain <- upper.boundOf(x, Direction.Sub).flatMap(inputHull)
        result <- lower.boundOf(y, Direction.Super).flatMap(resultFloor)
        if domain.jointOperands(JointMode.Union).distinct.forall { arm =>
          /** Both witnesses are ground, so the two substitutions commute. */
          def paid(guard: Constraint): Boolean =
            validateGuard(guard.substitute(x, arm).substitute(y, result))
          paid(g) && paid(h)
        }
      yield TLam(domain, result)
    fromBounds(g, h).orElse(fromBounds(h, g))
  case _ => None

/** A receipt entails its payload. One conjunct bounds an intersection, while a union
 *  needs a cover of both operands. Every leaf exported from the binders is a class. */
private def inputHull(bound: Type): Option[Type] = bound match
  case c: TClass => Some(c)
  case TJointType(JointMode.Union, left, right) =>
    for
      l <- inputHull(left)
      r <- inputHull(right)
    yield TJointType(JointMode.Union, l, r)
  case TJointType(JointMode.Inter, left, right) => inputHull(left).orElse(inputHull(right))
  case TNeg(TConstrained(TNeg(payload), _)) => inputHull(payload)
  case _ => None

/** A class below every payload introduces every result promise, regardless of its guard. */
private def resultFloor(bound: Type): Option[TClass] = bound match
  case c: TClass => Some(c)
  case TJointType(JointMode.Inter, left, right) =>
    resultFloor(left).filter(result => resultFloor(right).contains(result))
  case TConstrained(payload, _) => resultFloor(payload)
  case _ => None

/** Read an instantiated guard in subtype order. */
private def validateGuard(guard: Constraint)(using SubContext): Boolean =
  if guard.dir == Direction.Sub then validateSubtype(guard.left, guard.right)
  else validateSubtype(guard.right, guard.left)

/** Prove the instantiated comparison using lattice projections and injections. Using a promise
 *  or introducing a receipt requires its guard at the same assignment. Ground class comparisons
 *  use the same subclass and disjointness rules as the solver. */
private def validateSubtype(sub: Type, sup: Type)(using SubContext): Boolean = (sub, sup) match
  case _ if sameTypeSyntax(sub, sup) => true
  case (_, TJointType(JointMode.Inter, a, b)) => validateSubtype(sub, a) && validateSubtype(sub, b)
  case (TJointType(JointMode.Union, a, b), _) => validateSubtype(a, sup) && validateSubtype(b, sup)
  case (_, TJointType(JointMode.Union, a, b)) => validateSubtype(sub, a) || validateSubtype(sub, b)
  case (TJointType(JointMode.Inter, a, b), _) => validateSubtype(a, sup) || validateSubtype(b, sup)
  case (TConstrained(payload, guard), _) => validateGuard(guard) && validateSubtype(payload, sup)
  case (_, TNeg(TConstrained(TNeg(payload), guard))) =>
    validateSubtype(sub, payload) && validateGuard(guard)
  case (TClass(a, _), TClass(b, _)) => a.isSubClass(b)
  case (a: TClass, TNeg(b: TClass)) => areDisjointConstructors(a, b)
  case _ => false
