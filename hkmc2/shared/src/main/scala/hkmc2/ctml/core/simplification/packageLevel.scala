package hkmc2.ctml.core.simplification

import scala.annotation.tailrec

import hkmc2.ctml.core.makeJointType
import hkmc2.ctml.core.clauses.*
import hkmc2.ctml.core.structural.sameTypeSyntax
import hkmc2.ctml.core.type_.impls.getVarPolarities.getVarPolarities
import hkmc2.ctml.core.type_.wrapCtx
import hkmc2.ctml.core.type_.impls.containsVar
import hkmc2.ctml.types.*

extension (body: Type)
  /** Export the remaining private declarations and intervals after level simplification. A
   *  packaged guard can relate two compound endpoints directly. */
  def packageLevel(outs: SubClauses, level: Int, protectedVars: NoInlineVars): Type =
    val decls = outs.typeVarDecls
    val privateVars = decls.reverse.collect:
      case decl if decl.level >= level && !protectedVars.contains(decl.var_) &&
          !body.containsVar(decl.var_) => decl.var_

    /** Revisit earlier candidates when the removed interval was their only nested observation. */
    @tailrec
    def project(vars: List[TypeVar], guards: List[Constraint]): List[Constraint] =
      vars.iterator.flatMap(v => projectInterval(v, guards).map(v -> _)).nextOption() match
        case Some((v, next)) => project(vars.filterNot(_ == v), next)
        case None => guards

    body.wrapCtx(decls.map(_.var_), project(privateVars, outs.assertedBounds.map(_.toConstraint))) match
      case scheme @ TUniv(v, inner) if !protectedVars.contains(v) =>
        guardedArrow(v, inner).getOrElse(scheme)
      case other => other

/** When H occurs only in bounds L ≤ H ≤ U, every witness gives L ≤ U by transitivity.
 *  Conversely H = L satisfies both bounds. Each endpoint must be independent of H.
 *  Keep quantified endpoints available for solver instantiation on recursive producers. */
private def projectInterval(h: TypeVar, guards: List[Constraint]): Option[List[Constraint]] =
  val (related, independent) = guards.partition(_.containsVar(h))
  if related.isEmpty then return None
  related match
    case first :: second :: Nil if fixedEquation(h, first, second) => return Some(independent)
    case _ => ()
  val lowers = List.newBuilder[Type]
  val uppers = List.newBuilder[Type]
  val it = related.iterator
  while it.hasNext do
    val c = it.next()
    val (dir, t) = (c.left, c.right) match
      case (TVar(`h`), t) => (c.dir, t)
      case (t, TVar(`h`)) => (!c.dir, t)
      case _ => return None
    if t.containsVar(h) || !monotype(t) then return None
    if dir == Direction.Super then lowers += t else uppers += t
  val lower = lowers.result().foldRight[Type](TBot)(makeJointType(JointMode.Union, _, _))
  val upper = uppers.result().foldRight[Type](TTop)(makeJointType(JointMode.Inter, _, _))
  Some(if lower == TBot || upper == TTop then independent
    else Constraint(lower, Direction.Sub, upper) :: independent)

/** Fold and unfold supply a witness for X = F(X) at every assignment of the other variables.
 *  The caller checks that the result and all remaining guards are independent of X. */
private def fixedEquation(x: TypeVar, first: Constraint, second: Constraint): Boolean =
  /** The two constraints may occur in either order. */
  def matches(lower: Constraint, upper: Constraint): Boolean =
    lower.boundOf(x, Direction.Super).exists: layer =>
      upper.boundOf(x, Direction.Sub).exists(sameTypeSyntax(layer, _)) &&
        layer.containsVar(x) && monotype(layer) && !layer.getVarPolarities(x).negative
  matches(first, second) || matches(second, first)

/** Check all constructor positions, including both endpoints of nested guards. */
private def monotype(t: Type): Boolean = t match
  case _: TUniv => false
  case _ => t.components.forall(monotype)
