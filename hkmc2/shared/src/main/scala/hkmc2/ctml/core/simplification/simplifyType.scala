package hkmc2.ctml.core.simplification

import hkmc2.ctml.core.*
import hkmc2.ctml.core.context.*
import hkmc2.ctml.core.clauses.{hasVar as declares}
import hkmc2.ctml.core.subtyping.*
import hkmc2.ctml.core.var_.*
import hkmc2.ctml.core.type_.impls.substitute.substitute
import hkmc2.ctml.core.structural.{hasVar, sameTypeSyntax}
import hkmc2.ctml.types.*

/** Implementation of semantic type simplification. */
extension (type_ : Type)
  /** Simplify the type based on the information available in a context. */
  def simplify()(using ctx: SubContext, noInlineVars: NoInlineVars): Type =
    type_ match
      case TBot | TTop | TVar(_) | TClass(_) =>
        type_
      case TNeg(body) =>
        makeNegationType(
          body.simplify()
        )
      case TField(name, value) =>
        TField(name, value.simplify())
      case TTuple(left, right) =>
        TTuple(
          left.simplify(),
          right.simplify(),
        )
      case TLam(param, ret) =>
        TLam(
          param.simplify(),
          ret.simplify(),
        )
      case TJointType(mode, left, right) =>
        redundantJointOperand(mode, left, right).getOrElse(simplifyJoint(
          mode,
          left.simplify(),
          right.simplify(),
        ))
      case TApp(abs, arg) =>
        TApp(
          abs.simplify(),
          arg.simplify(),
        )
      case univ: TUniv =>
        coupledArrow(univ).getOrElse:
          simplifyUnderBinder(univ)((body, scope) => body.simplify()(using scope, noInlineVars))
      case TConstrained(body, constraint) =>
        // Solving a guard can choose one sufficient branch. Its body must be valid in every
        // branch satisfying the guard, so only the consequences of assuming it are available.
        val scope = ctx.assumeConstraint(constraint).getOrElse(ctx)
        simplifyConstrained(body.simplify()(using scope, noInlineVars), constraint.simplify())

/** Simplify a join or meet after both operands have already been simplified. */
private[simplification] def simplifyJoint(mode: JointMode, left: Type, right: Type)(using ctx: SubContext): Type =
  redundantJointOperand(mode, left, right)
    .getOrElse(hkmc2.ctml.core.combine.combine(mode, left, right))

/** Remove an operand that is an explicit bound of the other operand. Reading the bound directly
 *  also works when subtyping search decomposes its constrained types before looking up the bound.
 *  Check before simplifying the operands, since that can change the shape of the bound. */
private def redundantJointOperand(
  mode: JointMode,
  left: Type,
  right: Type,
)(using ctx: SubContext): Option[Type] =
  val dir = mode match
    case JointMode.Inter => Direction.Sub
    case JointMode.Union => Direction.Super
  (left, right) match
    case (TVar(var_), _) if sameTypeSyntax(var_.bound(dir), right) => Some(left)
    case (_, TVar(var_)) if sameTypeSyntax(var_.bound(dir), left) => Some(right)
    case _ => None

/** Enter a universal at a fresh name when its written binder shadows a caller variable.
 *  The new scope keeps the caller's bounds and hypotheses, including references to the shadowed
 *  name. A replacement read from them remains free beneath the new binder. */
private[simplification] def simplifyUnderBinder(univ: TUniv)(rewrite: (Type, SubContext) => Type)
    (using ctx: SubContext, noInlineVars: NoInlineVars): Type =
  val scoped = if ctx.declares(univ.var_) then
    val name = Iterator.continually(new TypeVar(newFreshVarName(), univ.var_.provenance))
      .find(v => !ctx.declares(v) && !univ.body.hasVar(v)).get
    TUniv(name, univ.body.substitute(univ.var_, TVar(name)))
  else univ
  val scope = ctx.declTypeVar(scoped.var_, TypeVarKind.Rigid)
  val body = rewrite(scoped.body, scope)
  simplifyUniv(scoped.var_, body, noInlineVars.contains(univ.var_))(using scope, noInlineVars) match
    // Keep the written name whenever substitution did not expose a free reference to it.
    case TUniv(bound, result) if bound == scoped.var_ && bound != univ.var_ &&
        !result.hasVar(univ.var_) =>
      TUniv(univ.var_, result.substitute(bound, TVar(univ.var_)))
    case result => result

/** Choose the least instance of an independent lower bound or inline a single-polarity binder. */
private def simplifyUniv(var_ : TypeVar, body: Type, protectedVar: Boolean)
    (using ctx: SubContext, noInlineVars: NoInlineVars): Type =
  leastIdentityInstance(var_, body) match
    case Some(instance) => return instance
    case None => ()

  if protectedVar then
    return TUniv(var_, body)

  guardedArrow(var_, body) match
    case Some(arrow) => return arrow
    case None => ()

  // This binder ranges over the whole lattice. Its occurrences in a nested guard count
  // at their guard polarity, along with any uses reached through other variables' bounds.
  val dependencies = nestedGuardDependencies(body)
  body.getInlinePolarities(var_, guardBoundUses(dependencies)) match
    case Some(_) =>
      body.inline(var_)
    case None =>
      TUniv(var_, body)

/** The intersection of all supertypes of L is L itself. X = L attains the bound of
 *  ∀X. (L ≤ X) ⇒ X precisely when L is independent of X. */
private[simplification] def leastIdentityInstance(var_ : TypeVar, body: Type): Option[Type] =
  body match
    case TConstrained(TVar(`var_`), guard) =>
      val (lower, upper) = if guard.dir == Direction.Sub then (guard.left, guard.right)
        else (guard.right, guard.left)
      Option.when(upper == TVar(var_) && !lower.hasVar(var_))(lower)
    case _ => None

/** Simplify a constrained type after its body and constraint have already been simplified. */
private[simplification] def simplifyConstrained(body: Type, constraint: Constraint)(using ctx: SubContext): Type =
  if checkConstraint(constraint) then
    body
  else
    makeConstrainedType(body, List(constraint))

extension (constraint: Constraint)
  /** Simplify both sides of a constraint in the ambient context, without assuming the guard. */
  def simplify()(using ctx: SubContext, noInlineVars: NoInlineVars): Constraint =
    val left = constraint.left.simplify()
    val right = constraint.right.simplify()
    val dir = constraint.dir
    redundantBound(left, dir, right).map(Constraint(left, dir, _))
      .orElse(redundantBound(right, !dir, left).map(Constraint(_, dir, right)))
      .getOrElse(Constraint(left, dir, right))

/** An independent conjunct of an upper bound may imply its recursive sibling, as in
 *  X ≤ P ∧ ¬({X ≤ P} ⟹ ⊥). The dual test applies to disjuncts of a lower bound. Limit these
 *  extra proof searches to recursive bounds: ordinary joint subsumption handles plain operands. */
private def redundantBound(endpoint: Type, dir: Direction, bound: Type)
    (using ctx: SubContext): Option[Type] = (endpoint, bound) match
  case (TVar(v), TJointType(mode, a, b)) if mode == dir.jointMode =>
    val recursiveA = a.hasVar(v)
    if recursiveA == b.hasVar(v) then None
    else
      val (keep, rest) = if recursiveA then (b, a) else (a, b)
      val scope = ctx.assumeConstraint(Constraint(endpoint, dir, keep))
      Option.when(scope.exists(s => checkConstraint(Constraint(endpoint, dir, rest))(using s)))(keep)
  case _ => None
