package hkmc2.ctml.core.inference

import hkmc2.ctml.core.{makeConstrainedType, makeJointType}
import hkmc2.ctml.core.structural.hasVar
import hkmc2.ctml.types.*

/** Choose the instance P = D when a generalized parameter occurs elsewhere only in direct
 *  upper bounds on one subsequent lambda. Their intersection D is required even when a
 *  partial application is discarded. Bounds in a returned value stay conditional. */
def widenCurriedDomain(scheme: Type, body: ELam): Type =
  val (vars, guarded) = scheme.getUnivComponents
  val (fn, guards) = guarded.getConstrainedComponents
  fn match
    case TLam(TVar(p), ret) if vars.contains(p) && !guards.exists(_.hasVar(p)) =>
      removeDomainGuards(p, ret, body) match
        case Some((domain, result)) if !result.hasVar(p) =>
          val arrow = TLam(domain, result)
          val wrapped = makeConstrainedType(arrow, guards)
          vars.filterNot(_ == p).foldRight(wrapped)(TUniv.apply)
        case _ => scheme
    case _ => scheme

/** Collect upper bounds at a single lambda. The caller checks the entire rebuilt result for P. */
private def removeDomainGuards(p: TypeVar, result: Type, lam: ELam): Option[(Type, Type)] =
  val (arrow, guards) = result.getConstrainedComponents
  arrow match
    case TLam(param, ret) =>
      val (uppers, others) = guards.partitionMap:
        case Constraint(TVar(`p`), Direction.Sub, d) => Left(d)
        case Constraint(d, Direction.Super, TVar(`p`)) => Left(d)
        case g => Right(g)
      if uppers.nonEmpty then
        Option.when(!uppers.exists(_.hasVar(p))):
          val domain = uppers.reduceRight(makeJointType(JointMode.Inter, _, _))
          (domain, makeConstrainedType(arrow, others))
      else
        lam.body match
          case next: ELam => removeDomainGuards(p, ret, next).map: (domain, rest) =>
            (domain, makeConstrainedType(TLam(param, rest), guards))
          case _ => None
    case _ => None
