package hkmc2.ctml.core.inference

import hkmc2.ctml.core.makeConstrainedType
import hkmc2.ctml.core.structural.hasVar
import hkmc2.ctml.types.*

/** Choose the instance P = D of a generalized parameter when its only other occurrence
 *  is the guard P ≤ D on a subsequent inferred lambda. This exports D → R, so even a
 *  discarded partial application must supply D. Bounds in a returned value stay conditional. */
def widenCurriedDomain(scheme: Type, body: ELam): Type =
  val (vars, guarded) = scheme.getUnivComponents
  val (fn, guards) = guarded.getConstrainedComponents
  fn match
    case TLam(TVar(p), ret) if vars.contains(p) && !guards.exists(_.hasVar(p)) =>
      removeDomainGuard(p, ret, body) match
        case Some((domain, result)) if !domain.hasVar(p) && !result.hasVar(p) =>
          val arrow = TLam(domain, result)
          val wrapped = makeConstrainedType(arrow, guards)
          vars.filterNot(_ == p).foldRight(wrapped)(TUniv.apply)
        case _ => scheme
    case _ => scheme

/** Walk the result arrows paired with actual lambda bodies. Removing one bound proposes
 *  an instance; the caller checks that the entire remaining result is independent of P. */
private def removeDomainGuard(p: TypeVar, result: Type, lam: ELam): Option[(Type, Type)] =
  val (arrow, guards) = result.getConstrainedComponents
  arrow match
    case TLam(param, ret) =>
      guards.collectFirst {
        case g @ Constraint(TVar(`p`), Direction.Sub, d) => (g, d)
        case g @ Constraint(d, Direction.Super, TVar(`p`)) => (g, d)
      } match
        case Some((bound, domain)) =>
          Some((domain, makeConstrainedType(arrow, guards.filterNot(_ == bound))))
        case None => lam.body match
          case next: ELam => removeDomainGuard(p, ret, next).map: (domain, rest) =>
            (domain, makeConstrainedType(TLam(param, rest), guards))
          case _ => None
    case _ => None
