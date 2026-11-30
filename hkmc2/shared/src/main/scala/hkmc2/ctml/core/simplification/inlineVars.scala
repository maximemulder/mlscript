package hkmc2.ctml.core.simplification

import hkmc2.ctml.core.clauses.*
import hkmc2.ctml.core.context.*
import hkmc2.ctml.core.structural.*
import hkmc2.ctml.core.subtyping.*
import hkmc2.ctml.core.type_.impls.getAllVarPolarities.*
import hkmc2.ctml.core.type_.impls.getVarPolarities.getVarPolarities
import hkmc2.ctml.types.*

/** Variables whose dependency on an enclosing level must survive simplification. */
case class NoInlineVars(vars: Set[TypeVar]):
  /** Check whether a variable must be preserved. */
  def contains(var_ : TypeVar): Boolean =
    vars.contains(var_)

/** The default policy permits inlining every variable. */
object NoInlineVars:
  /** Allow inlining when no variables have been explicitly protected. */
  given empty: NoInlineVars =
    NoInlineVars(Set.empty)

extension (type_ : Type)
  /** Find which bounds an inlining must preserve in the type and in the bounds of its guard
   *  dependencies. A variable observed at both polarities needs equal lower and upper bounds. */
  private[simplification] def getInlinePolarities(
    var_ : TypeVar,
    guardBoundUses: Set[PolarVar],
  )(using ctx: SubContext): Option[Polarities] =
    val guardPolarities = Polarities(
      guardBoundUses.contains(PolarVar(var_, Polarity.Negative)),
      guardBoundUses.contains(PolarVar(var_, Polarity.Positive)),
    )
    val polarities = Polarities.join(type_.getAllVarPolarities(var_), guardPolarities)

    if polarities == Polarities(false, false) then
      return Some(polarities)

    if polarities == Polarities(false, true) then
      if var_.isIndirectRecursive(Polarity.Positive) then
        return None

      return Some(polarities)

    if polarities == Polarities(true, false) then
      if var_.isIndirectRecursive(Polarity.Negative) then
        return None

      return Some(polarities)

    if checkEqual(var_.lowerBound, var_.upperBound) && !var_.isIndirectRecursive(Polarity.Negative) then
      return Some(polarities)

    None

/** Inline a private variable observed through the result, retained clauses and guard dependencies.
 *  If these observations need different witnesses, the two endpoints must be equivalent. */
private[simplification] def tryInlineVar(
  type_ : Type,
  var_ : TypeVar,
  outs: SubClauses,
  guardBoundUses: Set[PolarVar],
)(using ctx: SubContext): Option[(Type, SubClauses)] =
  val full = ctx.extend(outs)
  val guardPolarities = Polarities(
    guardBoundUses.contains(PolarVar(var_, Polarity.Negative)),
    guardBoundUses.contains(PolarVar(var_, Polarity.Positive)),
  )
  val observed = Polarities.join(type_.getAllVarPolarities(var_)(using full), guardPolarities)
  projectVariable(type_, var_, outs, observed, recover = false)

/** Free variables related to a quantified variable by a guard. Function construction can move
 *  the quantifier outside an arrow while the guard stays in its result. The direction-based
 *  polarities of the guard alone cannot justify eliminating those free variables. */
private[simplification] def nestedGuardDependencies(type_ : Type): Set[TypeVar] =
  val dependencies = Set.newBuilder[TypeVar]

  /** Collect the free variables of guards that mention an enclosing binder. */
  def visit(type_ : Type, binders: Set[TypeVar]): Unit = type_ match
    case TUniv(bound, body) => visit(body, binders + bound)
    case TConstrained(_, guard) if binders.nonEmpty =>
      val refs = guard.getVars
      if refs.exists(binders.contains) then dependencies ++= refs.diff(binders)
      type_.components.foreach(visit(_, binders))
    case _ => type_.components.foreach(visit(_, binders))

  visit(type_, Set.empty)
  dependencies.result()

/** Both bounds of a variable retained by a guard can constrain a later instantiation. Follow
 *  each bound at its own polarity. For example, if a list guard retains its element type A and
 *  A ≤ ⟨⊤, B⟩, its upper bound observes B negatively. A callback accepting B can also observe B
 *  positively, so replacing B by ⊤ in the pair would lose the callback's input requirement. */
private[simplification] def guardBoundUses(dependencies: Set[TypeVar])(using SubContext): Set[PolarVar] =
  dependencies.flatMap: variable =>
    variable.getTransDeps(Polarity.Negative).all ++ variable.getTransDeps(Polarity.Positive).all

/** Find guard dependencies in the result and in reachable upper bounds. For example, with
 *  `F ≤ S → R` and `R ≤ List[A]`, inlining the input `F` exposes a list guard that depends on
 *  `A`. Follow bounds in the direction selected by each occurrence so that the dependency is
 *  visible even while `R` is still a variable. Recursive bounds can revisit a variable. */
private[simplification] def reachableGuardDependencies(type_ : Type)(using ctx: SubContext): Set[TypeVar] =
  val dependencies = Set.newBuilder[TypeVar]
  val visited = scala.collection.mutable.Set.empty[PolarVar]

  /** Inspect the bound that inlining this occurrence would expose. */
  def visit(ref: PolarVar): Unit =
    if visited.add(ref) then
      ctx.varBound(ref.var_, ref.pol.dir).foreach: bound =>
        if ref.pol == Polarity.Negative then dependencies ++= nestedGuardDependencies(bound)
        bound.getDeps(ref.pol).all.foreach(visit)

  dependencies ++= nestedGuardDependencies(type_)
  type_.getDeps(Polarity.Positive).all.foreach(visit)
  dependencies.result()
