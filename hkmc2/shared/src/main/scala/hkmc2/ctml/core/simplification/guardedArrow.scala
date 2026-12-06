package hkmc2.ctml.core.simplification

import hkmc2.ctml.core.structural.{hasVar, sameTypeSyntax, TypeSyntaxKey}
import hkmc2.ctml.types.*

/** Each result promise gives an arrow by instantiating the quantified parameter at its domain.
 *  Arrow-domain distribution combines the arrows. Conversely, under the outer bound, returning
 *  their common payload satisfies every promise. See Simplification.guardedArrow? in CTMLCore. */
private[simplification] def guardedArrow(param: TypeVar, body: Type): Option[TLam] = body match
  case TConstrained(TLam(TVar(`param`), promises), outer) =>
    outer.boundOf(param, Direction.Sub).flatMap: domain =>
      uniformResult(param, domain, promises).map(TLam(domain, _))
  case _ => None

/** Match the domain and the union of the promised inputs modulo order, grouping, and duplicates.
 *  Once they agree, independence of the outer domain also guarantees independence of every input. */
private def uniformResult(param: TypeVar, domain: Type, promises: Type): Option[Type] =
  val arms = promises.jointOperands(JointMode.Inter)
  arms match
    case TConstrained(result, _) :: _ if !result.hasVar(param) && !domain.hasVar(param) =>
      val inputs = arms.flatMap:
        case TConstrained(value, guard) if sameTypeSyntax(value, result) =>
          guard.boundOf(param, Direction.Sub)
        case _ => None
      Option.when(inputs.size == arms.size &&
        unionOperands(inputs) == unionOperands(List(domain)))(result)
    case _ => None

/** Compare domain components modulo renaming of their own binders. */
private def unionOperands(types: List[Type]): Set[TypeSyntaxKey] =
  types.iterator.flatMap(_.jointOperands(JointMode.Union)).map(TypeSyntaxKey(_)).toSet
