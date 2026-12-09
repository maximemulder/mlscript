package hkmc2.ctml.core.subtyping

import hkmc2.ctml.core.clauses.*
import hkmc2.ctml.core.context.*
import hkmc2.ctml.core.simplification.eliminateLocalVars
import hkmc2.ctml.core.structural.{getVars, sameTypeSyntax}
import hkmc2.ctml.core.type_.wrapCtx
import hkmc2.ctml.core.type_.impls.getVarPolarities.getVarPolarities
import hkmc2.ctml.core.type_.impls.substitute.substitute
import hkmc2.ctml.types.*

/** Introduce an arbitrary target instance. As in Lean's Solve.forallRight, only constraints
 *  expressible in the outer scope may reach the caller. Any declarations in that output are
 *  private flexible witnesses. The opened rigid variables belong exclusively to this proof. */
def subtypeUnivSup(sub: Type, sup: TUniv)(using ctx: SubContext): SubClauses =
  val (variables, body) = sup.getUnivComponents
  val opening = ctx.mapTrail(t => t.copy(flow = t.flow ++ variables.map(_.provenance.root)))
  opening.withSubtypingLevel: level =>
    val (instance, decls) = instantiateUniv(variables, body, TypeVarKind.Rigid)(using level)
    val inner = level.extend(decls)
    val residual = subtype(sub, instance)(using inner).removeEffectiveBounds()
    val locals = decls.typeVars
    val rigids = locals.toSet
    /** Both endpoints of an asserted inequality must be in scope. */
    def escapes(b: Bound): Boolean = rigids(b.var_) || b.type_.getVars.exists(rigids)
    if !residual.assertedBounds.exists(escapes) then residual
    else
      val guards = instance.getConstrainedComponents._2
      // A private instance can depend on a rigid here, for example the witness X in id[X].
      // Project it under the same guards before trying to hoist it across X.
      val projected = if residual.typeVars.isEmpty then residual else
        val assumed = guards.foldLeft(Option(inner))((scope, g) =>
          scope.flatMap(_.assumeConstraint(g)))
        assumed.fold(SubClauses.empty)(_.eliminateLocalVars(residual))
      if !projected.assertedBounds.exists(escapes) then projected
      else (locals, extremalWitness(sup)) match
        case (x :: Nil, Some(witness)) if !residual.assertedBounds.exists(_.var_ == x) =>
          withAlternative(foldConstructor(sub, sup, witness)(using opening)):
            residual.mapBounds: b =>
              if escapes(b) then b.copy(type_ = b.type_.substitute(x, witness)) else b
        case _ =>
          // Projection can express an interval on its other endpoint. Keep the unprojected
          // witnesses if that would make a local rigid the owner of an outgoing inequality.
          val bounds = if projected.assertedBounds.exists(b => rigids(b.var_)) then residual
            else projected
          val closed = bounds.mapBounds: b =>
            if rigids(b.var_) then
              throw SearchInconclusive("cannot hoist a residual bound on a universal variable")
            if !escapes(b) then b
            else
              // For an outer P, P ≤ E under X,g becomes P ≤ ∀X.(g ⇒ E).
              // E ≤ P becomes ¬∀X.(g ⇒ ¬E) ≤ P. See closeUpper_iff and closeLower_iff in Lean.
              val upper = b.dir == Direction.Sub
              val body = if upper then b.type_ else b.type_.negate()
              val quantified = body.wrapCtx(locals, guards) match
                case TUniv(x, TVar(y)) if x == y => TBot
                case other => other
              b.copy(type_ = if upper then quantified else quantified.negate())
          // A single outer witness must satisfy both ends of its newly closed interval.
          constrainClauses(closed)(using opening)

/** For ∀X.(F(X) ≤ X ⇒ B(X)), covariant F and B attain the target at μF. An independent
 *  lower bound is its own least carrier. The dual independent upper bound attains an
 *  antitone body. Substituting the same witness throughout a residual proof preserves the
 *  relationships between its inequalities (Lean's Recursive.producer_equiv_of_occursAt). */
private def extremalWitness(scheme: TUniv): Option[Type] = scheme.body match
  case TConstrained(body, guard) =>
    val x = scheme.var_
    guard.boundOf(x, Direction.Super).filter(lower =>
      !lower.getVarPolarities(x).negative && !body.getVarPolarities(x).negative
    ).map: lower =>
      if lower.getVars(x) then TUniv(x, TConstrained(TVar(x), guard)) else lower
    .orElse(guard.boundOf(x, Direction.Sub).filter(upper =>
      !upper.getVars(x) && !body.getVarPolarities(x).positive))
  case _ => None

/** If a constructor contributes one arm of F and its recursive field is still unknown, folding
 *  F(μF) ≤ μF lets that field receive the closed carrier directly. This proof requires every
 *  field of the same arm. Other shapes keep the solution obtained by universal introduction. */
private def foldConstructor(source: Type, scheme: TUniv, witness: Type)
    (using ctx: SubContext): Option[SubClauses] =
  if !sameTypeSyntax(scheme, witness) || ctx.trail.containsInstance((source, scheme)) then
    return None

  /** Matching tags and intersections leave one covariant comparison per field. */
  def fields(a: Type, b: Type): Option[List[(Type, Type)]] = (a, b) match
    case (TClass(x), TClass(y)) if x == y => Some(Nil)
    case (TField(k, s), TField(j, t)) if k == j => Some(List((s, t)))
    case (TJointType(JointMode.Inter, l, r), TJointType(JointMode.Inter, m, n)) =>
      for
        left <- fields(l, m)
        right <- fields(r, n)
      yield left ::: right
    case _ => None

  val scoped = ctx.mapTrail(t => t.copy(instances = t.instances + ((source, scheme))))
  for
    guard <- scheme.body.getConstrainedComponents._2.headOption
    layer <- guard.boundOf(scheme.var_, Direction.Super)
    pairs <- layer.exactComponents(JointMode.Union).iterator.flatMap(fields(source, _))
      .find(_.exists((s, t) => s.isFlexVar && t == TVar(scheme.var_)))
  yield pairs.foldLeft(SubClauses.empty): (clauses, pair) =>
    val (value, required) = pair
    subtypeSeq(value, required.substitute(scheme.var_, witness), clauses)(using scoped)
