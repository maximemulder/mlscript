package hkmc2.ctml.core.subtyping

import hkmc2.ctml.config.config
import hkmc2.ctml.core.context.*
import hkmc2.ctml.core.structural.*
import hkmc2.ctml.types.*

// Decomposition of the union and intersection types of a subtyping judgment.

// The joint types of a judgment `τ ≤ σ` are decomposed by two kinds of rules, which are selected by
// the polarity of the type alone: `τ` is at the negative polarity, and `σ` at the positive one.
// - The invertible rules decompose a union at the negative polarity (`τ₁ ∨ τ₂ ≤ σ` iff `τ₁ ≤ σ` and
//   `τ₂ ≤ σ`) and an intersection at the positive polarity (`τ ≤ σ₁ ∧ σ₂` iff `τ ≤ σ₁` and
//   `τ ≤ σ₂`). Both judgments must hold, and no derivation is lost by applying them (see
//   `splitAll`).
// - The choice rules decompose an intersection at the negative polarity (`τ₁ ∧ τ₂ ≤ σ` if `τ₁ ≤ σ`
//   or `τ₂ ≤ σ`) and a union at the positive polarity (`τ ≤ σ₁ ∨ σ₂` if `τ ≤ σ₁` or `τ ≤ σ₂`).
//   Either judgment may hold, and each of them forgets an operand, so that these rules are not
//   invertible (see `splitAny`).

// Selecting these rules by the polarity alone matters, since decomposing a joint type whatever its
// polarity accepts combinations that are not rules:
// - Distributing intersections over unions to expose a union at the positive polarity, for the
//   choice rule to explore, takes a time exponential in the number of unions.
// - Splitting lambda types into intersections at the negative polarity lets the choice rule keep a
//   single one of them: `(A ∨ B) → C ≤ α → C` is then not derived from `α ≤ A ∨ B`, since it is
//   explored as `A → C ≤ α → C` or `B → C ≤ α → C`.
// - Keeping the same polarity under negations and in lambda parameters replaces the variables that
//   occur there by their bound of the wrong direction, which is unsound: e.g. `C ≤ ¬α` is then
//   derived from a lower bound `(A → A) ∧ (B → B)` of `α`, and `α → C ≤ A → C` from an upper bound
//   `A ∨ B` of `α`.

/** The kind of rule that decomposes a joint type in a subtyping judgment. */
private enum SplitRule:
  /** The invertible rules, whose two judgments must both hold. */
  case All
  /** The choice rules, of which either of the two judgments may hold. */
  case Any

  /** Check whether the rule decomposes the joint types of a given mode at a given polarity. */
  def decomposes(mode: JointMode, pol: Polarity): Boolean =
    this match
      case All => !mode.isNaturalPol(pol)
      case Any => mode.isNaturalPol(pol)

/** Where a split may duplicate a sibling to distribute a joint or an arrow. */
private enum Distribution:
  /** Expose components through joints of the requested mode, negations and fields. */
  case Disabled
  /** Enable distribution after descending into a field or an arrow. */
  case UnderConstructors
  /** Enable distribution at this position as well. */
  case Enabled

  /** Distribution available within a field or an arrow. */
  def inside: Distribution = if this == Disabled then Disabled else Enabled

private object Distribution:
  /** Search expands joint types on the left of a judgment and inside fields and arrows. */
  def forJudgment(pol: Polarity): Distribution =
    if pol == Polarity.Negative then Enabled else UnderConstructors

extension (var_ : TypeVar)
  /** Get the bound that replaces a rigid variable at a polarity when splitting a type, which is its
   *  upper bound at the negative polarity, and its lower bound at the positive polarity.
   *
   *  `visited` are the rigid variables that have already been replaced by their bound, including
   *  this one, whose direct occurrences are removed from the bound. */
  private def splitBound(pol: Polarity, visited: Set[TypeVar])(using ctx: SubContext): Type =
    var_.bound(pol.dir).removeDirectVars(visited, pol)

  /** Check whether replacing an occurrence of a rigid variable by its bound loses no derivation,
   *  given the other types of the judgment.
   *
   *  This is the case when the variable occurs in none of them. The judgment is then monotone in the
   *  variable, so that it holds for every type between the bounds of the variable iff it holds for
   *  the bound. Otherwise, the judgment may rely on the occurrences of the variable being the same
   *  type: e.g. `α ≤ α ∨ C` does not hold once its left `α` is replaced by an upper bound `A ∨ B`.
   *
   *  This is also the case when the bounds of the variable are equal, since it is then equal to its
   *  bound, whatever its other occurrences.
   *
   *  This is only an approximation in two cases, in which a derivation may still be lost:
   *  - The occurrences of the variable in the bounds of the other variables of the judgment are not
   *    considered.
   *  - A flexible variable of the judgment may be solved by a type that mentions the variable, which
   *    the replacement prevents: e.g. `β → C ≤ α → C` is solved by `β ≥ α`, but by `β ≥ A ∨ B` once
   *    `α` is replaced by an upper bound `A ∨ B`. Flexible variables do not prevent the replacement,
   *    since flow-sensitive inference relies on the case analysis that it enables, on judgments that
   *    do contain flexible variables. */
  private def isBoundExact(rest: List[Type])(using ctx: SubContext): Boolean =
    !rest.exists(_.hasVar(var_)) || var_.hasEqualBounds

/** The judgment information needed to split through rigid bounds during proof search. */
private case class BoundLookup(ctx: SubContext, rest: List[Type],
    operand: Boolean = false, visited: Set[TypeVar] = Set.empty):
  /** Descend under a constructor, accounting for the sibling in the same judgment. */
  def nested(sibling: Type): BoundLookup = copy(rest = sibling :: rest, operand = true)

  /** Replace a variable only when search permits forgetting its identity at this occurrence. */
  def bound(v: TypeVar, rule: SplitRule, pol: Polarity): Option[Type] =
    given SubContext = ctx
    Option.when(v.isRigid && !visited(v) && (rule == SplitRule.Any || v.isBoundExact(rest))
        && (!operand || v.isAcyclicLookup(pol)))(v.splitBound(pol, visited + v))

extension (type_ : Type)
  /** Split a type in two types by the invertible rule of its polarity, if it can be decomposed as a
   *  union at the negative polarity, or as an intersection at the positive polarity.
   *
   *  The type is decomposed through the equivalences that expose such a joint type:
   *  - The De Morgan laws.
   *  - The distributivity of lambda types over the unions of their parameter and the intersections
   *    of their return type, at the positive polarity.
   *  - The distributivity of joint types over the joint types of the other mode, but only at the
   *    negative polarity and inside lambda types (see `split`).
   *
   *  Search may also split through the bounds of rigid variables (see `BoundLookup`). */
  def splitAll(pol: Polarity, other: Type)(using ctx: SubContext): Option[(Type, Type)] =
    type_.split(SplitRule.All, pol, Distribution.forJudgment(pol), Some(BoundLookup(ctx, List(other))))

  /** Expose one union or intersection whose combination equals this type under every
   *  substitution. Variables stay opaque. With product expansion disabled, only direct
   *  joints, negations and fields are traversed. Enabling it uses the same distributivity
   *  strategy as invertible subtyping, including arrow intersections. */
  def splitExact(mode: JointMode, expandProducts: Boolean = false): Option[(Type, Type)] =
    val pol = if mode == JointMode.Union then Polarity.Negative else Polarity.Positive
    val distribution = if expandProducts then Distribution.forJudgment(pol) else Distribution.Disabled
    type_.split(SplitRule.All, pol, distribution, None)

  /** Collect exact components without distributing products of alternatives. */
  def exactComponents(mode: JointMode): List[Type] =
    /** Visit leaves in operand order, including both branches of a left-associated joint. */
    @scala.annotation.tailrec
    def collect(todo: List[Type], leaves: List[Type]): List[Type] = todo match
      case Nil => leaves.reverse
      // De Morgan may expose a component such as ¬¬X in ¬(¬X ∨ ¬Y).
      case TNeg(TNeg(body)) :: tail => collect(body :: tail, leaves)
      case head :: tail => head.splitExact(mode) match
        case Some(left, right) => collect(left :: right :: tail, leaves)
        case None => collect(tail, head :: leaves)
    collect(List(type_), Nil)

  /** Split a type in two types by the choice rule of its polarity, if it is an intersection at the
   *  negative polarity, or a union at the positive polarity.
   *
   *  Unlike `splitAll`, only the De Morgan laws are used to expose such a joint type: the types
   *  that the invertible rules can decompose must have been decomposed first, so that there is
   *  nothing left to distribute. Lambda types are not split either, since their intersections are
   *  only decomposed by the invertible rule of the positive polarity.
   *
   *  The type is also decomposed through the bounds of its rigid variables (see `split`). */
  def splitAny(pol: Polarity)(using ctx: SubContext): Option[(Type, Type)] =
    type_.split(SplitRule.Any, pol, Distribution.Disabled, Some(BoundLookup(ctx, Nil)))

  /** Split a type in two types by a rule at a polarity (see `splitAll` and `splitAny`).
   *
   *  `distribution` determines where joint types distribute over the opposite joint mode.
   *
   *  This is the case on the left of a judgment, which is normalised towards a union of
   *  intersections. It is not the case on the right, whose unions are left to the choice rule: once
   *  the left of a judgment is an intersection of types that are not unions, it is compared to the
   *  operands of the unions and intersections of the right as they are. The right is not normalised
   *  towards an intersection of unions, since this is exponential in the number of intersections of
   *  the unions of the right, which is the shape of the lower bounds joined by `joinBounds` (the
   *  CTML tests then time out).
   *
   *  It is however the case inside the lambda types of both sides. An intersection of lambda types
   *  on the left is compared to a lambda type on the right one lambda type at a time, by the choice
   *  rule, so that the lambda type on the right must first be decomposed as much as possible: e.g.
   *  `(A → B) ∧ (A → C) ≤ A → (D ∨ (B ∧ C))` is only derived from `A → (D ∨ B)` and `A → (D ∨ C)`.
   *
   *  The carrier matcher disables distribution throughout to avoid products of alternatives.
   *  Only proof search supplies a lookup, which tracks siblings and visited variables. */
  private def split(rule: SplitRule, pol: Polarity, distribution: Distribution,
      lookup: Option[BoundLookup]): Option[(Type, Type)] =
    type_ match
      // A rigid variable is replaced by its bound. Unlike the other cases, this is not an
      // equivalence in general, since the variable itself is forgotten.
      // - The invertible rules only replace a variable when this loses no derivation, which is
      //   mainly when it occurs nowhere else in the judgment (see `isBoundExact`). Replacing any
      //   variable loses the derivations that relate its occurrences: e.g. given an upper bound
      //   `A ∨ B` of `α`, `∀β. β → β ≤ α → α` would be explored as `∀β. β → β ≤ A → α` and
      //   `∀β. β → β ≤ B → α`, and `α ∧ A ≤ α` as `A ∧ A ≤ α` and `B ∧ A ≤ α`, which all fail.
      // - The choice rules replace any variable, since they forget an operand anyway.

      // A variable that occurs elsewhere is thus not analysed by cases by the invertible rules:
      // e.g. `(A → C) ∧ (B → C) ≤ α → (α ∨ C)` is not derived. This would require each case to keep
      // the variable, as in `(α ∧ A) → (α ∨ C)` and `(α ∧ B) → (α ∨ C)`, and so to remember that the
      // variable has already been met with its bound, since it could otherwise be split forever.

      // Only proof search replaces a variable (see `BoundLookup`). Its bound only approximates
      // the variable. Assuming the bound in its place can strengthen the judgment, for example
      // from `α ∨ β ≤ Int` to `τ ∨ β ≤ Int` given an upper bound `τ` of `α` (see `assume`).

      // A variable that is an operand of the type being split, rather than that type itself, is
      // only replaced when the lookup of its bound is acyclic (see `isAcyclicLookup`). Replacing an
      // operand keeps the other operands, so that the judgment grows at each turn of a cycle of
      // bounds and never repeats: `B ∧ Int ≤ Str` is resolved as `(B ∧ Int) ∧ Int ≤ Str`
      // given `B ≤ A ∧ Int` and `A ≤ B ∨ Str`, and so on. Replacing the type itself repeats the
      // judgment exactly at each turn of the cycle instead, which the trail cuts (see
      // `SubtypingTrail`), so the type itself is replaced whatever its bounds.
      case TVar(v) => lookup.flatMap: search =>
        search.bound(v, rule, pol).flatMap(_.split(rule, pol, distribution,
          Some(search.copy(visited = search.visited + v))))

      case TNeg(TVar(v)) => lookup.flatMap: search =>
        search.bound(v, rule, !pol).flatMap(t => TNeg(t).split(rule, pol, distribution,
          Some(search.copy(visited = search.visited + v))))

      // A closed class denotes exactly the union of its declared nominal variants.
      // Expand tags only, leaving recursive field declarations behind the variant tags.
      case ClassType(tag, arguments) if rule == SplitRule.All && pol == Polarity.Negative =>
        lookup.filter: search =>
          !config.opaqueClosedClasses || search.ctx.trail.observedFamilies(tag)
        .flatMap: search =>
          val family = search.ctx.getClassDef(tag)
          if arguments.nonEmpty && family.parameters.size != arguments.size then None
          else
            val cases = family.variants.map: variant =>
              val params = search.ctx.getClassDef(variant).parameters
              ClassType(variant, if params.isEmpty then Nil else arguments)
            cases match
              case first :: rest =>
                val remaining =
                  rest.reduceOption(TJointType(JointMode.Union, _, _)).getOrElse(TBot)
                Some(first, remaining)
              case Nil => None

      case TNeg(cls @ ClassType(_, _)) =>
        cls.split(rule, !pol, distribution, lookup).map((left, right) => (TNeg(left), TNeg(right)))

      case TNeg(TNeg(body)) =>
        body.split(rule, pol, distribution, lookup)

      // A negated joint type is the joint type of the dual mode by the De Morgan laws.
      case TNeg(TJointType(jointMode, left, right)) =>
        TJointType(!jointMode, TNeg(left), TNeg(right)).split(rule, pol, distribution, lookup)

      // A field distributes over both unions and intersections of its payload. Negation reverses
      // the polarity of that decomposition; it does not move inside the field.
      case TNeg(field: TField) =>
        field.split(rule, !pol, distribution, lookup)
          .map((left, right) => (TNeg(left), TNeg(right)))

      case TField(name, value) if rule == SplitRule.All =>
        value.split(rule, pol, distribution.inside, lookup.map(_.copy(operand = true)))
          .map((left, right) => (TField(name, left), TField(name, right)))

      // A negated lambda type is split at the opposite polarity.
      case TNeg(lam: TLam) =>
        lam.split(rule, !pol, distribution, lookup).map((left, right) => (TNeg(left), TNeg(right)))

      case TJointType(jointMode, left, right) if rule.decomposes(jointMode, pol) =>
        Some(left, right)

      // Distribute a joint type over the joint types of the other mode that its operands expose.
      case TJointType(jointMode, left, right) if rule == SplitRule.All && distribution == Distribution.Enabled =>
        left.split(rule, pol, distribution, lookup.map(_.nested(right))) match
          case Some(innerLeft, innerRight) =>
            Some(
              structuralCombine(jointMode, innerLeft,  right),
              structuralCombine(jointMode, innerRight, right),
            )
          case None =>
            right.split(rule, pol, distribution, lookup.map(_.nested(left))).map((innerLeft, innerRight) =>
              (
                structuralCombine(jointMode, left, innerLeft),
                structuralCombine(jointMode, left, innerRight),
              )
            )

      // Distribute a lambda type over the unions of its parameter, which is at the opposite
      // polarity, and over the intersections of its return type.
      case TLam(param, ret) if distribution != Distribution.Disabled && pol == Polarity.Positive =>
        param.split(rule, !pol, distribution.inside, lookup.map(_.nested(ret))) match
          case Some(left, right) =>
            Some(
              TLam(left,  ret),
              TLam(right, ret),
            )
          case None =>
            ret.split(rule, pol, distribution.inside, lookup.map(_.nested(param))).map((left, right) =>
              (
                TLam(param, left),
                TLam(param, right),
              )
            )

      case _ =>
        None
