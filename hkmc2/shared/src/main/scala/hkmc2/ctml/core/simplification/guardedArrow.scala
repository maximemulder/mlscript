package hkmc2.ctml.core.simplification

import hkmc2.ctml.core.structural.{hasVar, sameTypeSyntax, TypeSyntaxKey}
import hkmc2.ctml.types.*

/** Each result promise supplies an arrow on the part of the input that pays all its guards.
 *  Arrow-domain distribution combines the instances. Conversely, the common payload satisfies
 *  every promise. See Simplification.guardedArrow? in CTMLCore. */
private[simplification] def guardedArrow(param: TypeVar, body: Type): Option[TLam] =
  /** Every input and the common payload must be expressible outside the binder. */
  def arrow(domain: Type, promises: Type): Option[TLam] =
    if domain.hasVar(param) then None
    else cover(param, promises).collect:
      case Cover(inputs, result) if covers(inputs, domain) => TLam(domain, result)

  body match
    case TConstrained(TLam(TVar(`param`), promises), outer) =>
      outer.boundOf(param, Direction.Sub).flatMap(arrow(_, promises))
    case TLam(TVar(`param`), promises) => arrow(TTop, promises)
    case _ => None

/** The promised inputs and their common result, expressed outside the binder. */
private case class Cover(inputs: Type, result: Type)

/** Nested guards restrict inputs by intersection. Separate promises contribute a union of inputs.
 *  A payload independent of the parameter is kept whole, including its own intersections. */
private def cover(param: TypeVar, promises: Type): Option[Cover] = promises match
  case TConstrained(value, guard) =>
    guard.boundOf(param, Direction.Sub).filterNot(_.hasVar(param)).flatMap: domain =>
      if !value.hasVar(param) then Some(Cover(domain, value))
      else cover(param, value).map: nested =>
        Cover(TJointType(JointMode.Inter, domain, nested.inputs), nested.result)
  case TJointType(JointMode.Inter, left, right) =>
    for
      l <- cover(param, left)
      r <- cover(param, right) if sameTypeSyntax(l.result, r.result)
    yield Cover(TJointType(JointMode.Union, l.inputs, r.inputs), l.result)
  case _ => None

/** Prove inclusion between the input and the union of promised domains. A nested promise
 *  contributes an intersection. Complementary disjuncts cover every input. */
private def covers(inputs: Type, domain: Type): Boolean =
  val parts = inputs.jointOperands(JointMode.Union)
  val keys = parts.iterator.map(TypeSyntaxKey(_)).toSet
  val exhaustive = parts.exists:
    case TTop => true
    case TNeg(t) => t.jointOperands(JointMode.Union).forall(p => keys(TypeSyntaxKey(p)))
    case _ => false
  exhaustive || domain.jointOperands(JointMode.Union).forall: input =>
    input == TBot || input.jointOperands(JointMode.Inter).exists(t => keys(TypeSyntaxKey(t))) ||
      parts.exists:
        case TJointType(JointMode.Inter, l, r) => covers(l, input) && covers(r, input)
        case _ => false
