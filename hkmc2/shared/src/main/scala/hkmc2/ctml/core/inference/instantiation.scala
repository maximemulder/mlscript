package hkmc2.ctml.core.inference

import hkmc2.ctml.core.context.*
import hkmc2.ctml.core.subtyping.carrierSubstitutionFits
import hkmc2.ctml.core.type_.*
import hkmc2.ctml.core.type_.impls.substitute.substitute
import hkmc2.ctml.types.*

/** Instantiate leading universals with explicit type arguments. Guards stay on the result: an
 *  application chooses a type witness but does not assume or discard its obligations. Transparent
 *  aliases expose universals; arbitrary bounds and inferred variables do not select a witness. */
def instantiateExplicit(type_ : Type, arguments: List[Type])(using SubContext): Type =
  instantiateArguments(type_, arguments, Set.empty)

/** Consume arguments without revisiting a transparent alias before a universal is exposed. */
private def instantiateArguments(type_ : Type, arguments: List[Type], seen: Set[TypeVar])
  (using SubContext): Type =
  arguments match
    case Nil => type_
    case argument :: rest => type_ match
      case TUniv(variable, body) =>
        instantiateArguments(body.substitute(variable, argument), rest, Set.empty)
      case TConstrained(body, guard) =>
        TConstrained(instantiateArguments(body, arguments, seen), guard)
      case TVar(variable) if variable.isRigid && !seen.contains(variable) &&
          variable.hasEqualBounds =>
        instantiateArguments(variable.upperBound, arguments, seen + variable)
      case _ =>
        throw TypeError(Some(s"Cannot apply a type argument to non-universal type ${type_}."))

/** Select the expected result for a universal whose arrow returns its bound variable.
 *  Substitution retains every guard on the instance. Only exact rigid aliases expose a scheme. */
private[inference] def expectedResultInstance(callee: Type, target: Type)
    (using SubContext): Option[Type] =
  /** Stop on alias cycles or a callee whose outer binder does not determine the result. */
  def instance(t: Type, seen: Set[TypeVar]): Option[Type] = t match
    case TUniv(x, body) => body.getConstrainedComponents._1 match
      case TLam(_, TVar(y)) if x == y && carrierSubstitutionFits(List(body), x, target) =>
        Some(body.substitute(x, target))
      case _ => None
    case TConstrained(body, guard) => instance(body, seen).map(TConstrained(_, guard))
    case TVar(v) if !seen(v) && v.isRigid && v.hasEqualBounds =>
      instance(v.upperBound, seen + v)
    case _ => None
  instance(callee, Set.empty)
