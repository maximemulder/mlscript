package hkmc2.ctml.core.subtyping

import hkmc2.ctml.core.context.*
import hkmc2.ctml.core.makeJointType
import hkmc2.ctml.core.structural.{hasVar, sameTypeSyntax}
import hkmc2.ctml.core.type_.impls.getVarPolarities.getVarPolarities
import hkmc2.ctml.core.type_.impls.substitute.substitute
import hkmc2.ctml.types.*

/** At X ≤ U, a covariant data layer F(X) is below U when F(U) ≤ U. Pay that obligation
 *  read-only in the incoming context. The remaining union operands still need propagation.
 *  Try this before opening a variable, quantifier or union on the right, where choosing an
 *  instance or branch can constrain X. Other free parameters keep their ordinary checks. */
private[subtyping] def unpaidLowerBounds(x: TypeVar, lower: Type, upper: Type)
    (using ctx: SubContext): Option[List[Type]] =
  if ctx.trail.checking.nonEmpty || !carrierSyntaxFits(List(lower, upper)) then return None
  val target = upper match
    case TVar(v) if v.isRigid && v.hasEqualBounds => v.upperBound
    case t => t
  target match
    case _: TVar | _: TUniv | TJointType(JointMode.Union, _, _) =>
    case _ => return None
  if !lower.hasVar(x) || upper.hasVar(x) then return None

  /** Data constructors are covariant in every field and tuple component. */
  def unaryData(t: Type): Boolean = t match
    case TField(_, value) => unaryData(value)
    case TTuple(l, r) => unaryData(l) && unaryData(r)
    case TJointType(_, l, r) => unaryData(l) && unaryData(r)
    case TVar(y) => x == y
    case _: TClass | TBot | TTop => true
    case _ => false

  val parts = lower.exactComponents(JointMode.Union)
  val unpaid = parts.filterNot: part =>
    part != TVar(x) && unaryData(part) && part.hasVar(x) &&
      carrierSubstitutionFits(List(part), x, upper) && checkSubtype(part.substitute(x, upper), upper)
  Option.when(unpaid.size < parts.size)(unpaid)

/** Remove Boolean self occurrences from a bound without unfolding structural recursion.
 *  Pointwise, `X ≤ U(X)` iff `X ≤ U(Top)`, and `L(X) ≤ X` iff `L(Bot) ≤ X`, when
 *  substitution traverses only unions, intersections, and complements. All other types are
 *  opaque atoms, even if they contain X: membership in X at the value being tested says nothing
 *  about membership of its fields or function results in X. Guards and quantifiers are opaque
 *  for the same reason. This equivalence needs neither monotonicity nor a recursive witness.
 */
def normalizeRecursiveBound(var_ : TypeVar, dir: Direction, bound: Type): Type =
  val replacement = dir match
    case Direction.Sub => TTop
    case Direction.Super => TBot

  /** Restrict Boolean membership in the bounded variable at the current value only. */
  def restrict(type_ : Type): Type = type_ match
    case TVar(other) if other == var_ => replacement
    case TNeg(body) => restrict(body).negate()
    case TJointType(mode, left, right) => makeJointType(mode, restrict(left), restrict(right))
    case _ => type_

  restrict(bound) match
    case t @ TJointType(mode, a, b) if mode == dir.jointMode && a.getClass == b.getClass &&
        a.hasVar(var_) && b.hasVar(var_) =>
      /** F(X) ≤ X implies F(F(X)) ≤ F(X) ≤ X for monotone F. The upper-bound case is dual. */
      def iterates(f: Type, twice: Type): Boolean =
        !f.getVarPolarities(var_).negative && sameTypeSyntax(f.substitute(var_, f), twice)
      if iterates(a, b) then a else if iterates(b, a) then b else t
    case other => other
