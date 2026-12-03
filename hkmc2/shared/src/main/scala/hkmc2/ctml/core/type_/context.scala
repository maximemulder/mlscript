package hkmc2.ctml.core.type_

import scala.collection.mutable

import hkmc2.ctml.core.structural.getVars
import hkmc2.ctml.core.type_.impls.substitute.substitute
import hkmc2.ctml.core.var_.newFreshVarName
import hkmc2.ctml.core.context.*
import hkmc2.ctml.core.makeConstrainedType
import hkmc2.ctml.core.clauses.*
import hkmc2.ctml.core.subtyping.*
import hkmc2.ctml.core.type_.impls.*
import hkmc2.ctml.types.*
import hkmc2.ctml.utils.*

extension (type_ : Type)
  /** Give every binder opened at this level its own name. A binder hoisted across a parameter
   *  or sibling must also preserve that position's free names and the caller declarations.
   *  For a nested lambda, its leading context was packaged by the inner inference level. */
  def hoistCtx(returnsInferredLambda: Boolean = false)(using ctx: SubContext): Type =
    given callerVars: Set[TypeVar] = ctx.clauses.typeVars.toSet
    lazy val names = mutable.Set.from(callerVars ++ type_.getVars)
    /** Reserve a name in the common scope where all hoisted variables will be solved. */
    given reserve: (TypeVar => TypeVar) = v =>
      if names.add(v) then v
      else Iterator.continually(new TypeVar(newFreshVarName(), v.provenance)).find(names.add).get
    type_ match
      case TLam(param, ret) if returnsInferredLambda =>
        hoistTypeCtx(ret, None)(TLam(param, _))
      case _ => hoistTypeCtx(type_, None)(identity)

  /** Unwrap the contextual information (quantified variables and constraints) in the top level of
   *  a type. */
  def unwrapCtx: (Type, UnsolvedClauses) =
    type_ match
      case TUniv(var_, body) =>
        val (recBody, recClauses) = body.unwrapCtx
        (recBody, UnsolvedClause.Var(var_) :: recClauses)
      case TConstrained(body, constraint) =>
        val (recBody, recClauses) = body.unwrapCtx
        (recBody, UnsolvedClause.Constr(constraint) :: recClauses)
      case _ =>
        (type_, UnsolvedClauses.empty)

  /** Wrap contextual information around a type using universal and constrained types. */
  def wrapCtx(clauses: SubClauses): Type =
    type_.wrapCtx(clauses.typeVars, clauses.assertedBounds.map(_.toConstraint))

  /** Guard a body before binding the surviving variables in declaration order. */
  def wrapCtx(vars: List[TypeVar], guards: List[Constraint]): Type =
    val constrained = makeConstrainedType(type_, guards)
    vars.filter(constrained.containsVar).foldLeft(constrained)((body, v) => TUniv(v, body))

  /** Quantify/wrap contextual information around a type. */
  def quantifyCtx(clauses: SubClauses): Type =
    type_.wrapCtx(clauses)

/** Open leading guards unconditionally. Below an arrow, only binders opened in that result
 *  are available as witnesses. A guard mentioning a caller declaration stays conditional. */
private def hoistTypeCtx(type_ : Type, witnesses: Option[Set[TypeVar]])(parent: Type => Type)
    (using reserve: TypeVar => TypeVar, callerVars: Set[TypeVar]): Type =
  type_ match
    case TUniv(var_, body) =>
      val fresh = reserve(var_)
      val scoped = if fresh == var_ then body else body.substitute(var_, TVar(fresh))
      TUniv(fresh, hoistTypeCtx(scoped, witnesses.map(_ + fresh))(parent))
    case TConstrained(body, guard) if witnesses.forall(binders =>
        val vars = guard.getVars
        vars.exists(binders) && !vars.exists(callerVars)) =>
      TConstrained(hoistTypeCtx(body, witnesses)(parent), guard)
    case TLam(param, ret) =>
      hoistTypeCtx(ret, Some(Set.empty))(ret => parent(TLam(param, ret)))
    // Hoisting a constrained type out of a type gives a supertype of that type, which is equal to it
    // when the guard holds. Out of an intersection, this loses the other operand when the guard does
    // not hold: `τ ∧ ({c} ⟹ σ)` is then `τ`, while `{c} ⟹ τ ∧ σ` is `⊤`. Constrained types are thus
    // not hoisted out of intersections, which would notably require the guards of all the conjuncts
    // of a joined lower bound to hold at once (see `joinVarBounds`): the result of `bop` in
    // `ctmlLet.mls` would be `⊥`.
    case TJointType(JointMode.Union, left, right) =>
      hoistTypeCtx(left, witnesses): l =>
        hoistTypeCtx(right, witnesses)(r => parent(TJointType(JointMode.Union, l, r)))
    case _ =>
      parent(type_)
