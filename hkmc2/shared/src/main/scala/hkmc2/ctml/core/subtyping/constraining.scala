package hkmc2.ctml.core.subtyping

import hkmc2.ctml.config.*
import hkmc2.ctml.core.{is, isSubClass, makeJointType, nominalArguments, nominalField}
import hkmc2.ctml.core.clauses.*
import hkmc2.ctml.core.context.*
import hkmc2.ctml.core.combine.*
import hkmc2.ctml.core.type_.*
import hkmc2.ctml.core.type_.impls.substitute.substitute
import hkmc2.ctml.core.var_.*
import hkmc2.ctml.core.inference.*
import hkmc2.ctml.core.structural.{getVars, isAcyclicLookup, sameTypeSyntax}
import hkmc2.ctml.types.*
import hkmc2.ctml.utils.*

/** Constrain a set clauses to hold in the context. */
def constrainClauses(clauses: SubClauses)(using ctx: SubContext): SubClauses =
  // Effective bounds are combinations of asserted bounds, which are constrained themselves.
  clauses.removeEffectiveBounds().elems.foldRight(SubClauses.empty)((clause, clauses) => ctx.seqUnit(constrainClause(clause), clauses))

/** Constrain a clause to hold in the context. */
def constrainClause(clause: SubClause)(using ctx: SubContext): SubClauses =
  clause match
    case decl: ClassDecl =>
      SubClauses.single(decl)
    case decl: TypeVarDecl =>
      SubClauses.single(decl)
    case Bound(var_, dir, type_, _) =>
      subtypeDir(TVar(var_), type_, dir)

/** Sequentially constrain a type to be a subtype of another type in a context. */
def subtypeSeq(sub: Type, sup: Type, ins: SubClauses)(using ctx: SubContext): SubClauses =
  ctx.seqUnit(subtype(sub, sup), ins)

/** Constrain a type to be a subtype or supertype of another type according to a typing direction. */
def subtypeDir(left: Type, right: Type, dir: Direction)(using ctx: SubContext): SubClauses =
  dir match
    case Direction.Sub =>
      subtype(left, right)
    case Direction.Super =>
      subtype(right, left)

/** Sequentially constrain a type to be a subtype or supertype of another type according to a typing direction in a context. */
def subtypeDirSeq(left: Type, right: Type, dir: Direction, ins: SubClauses)(using ctx: SubContext): SubClauses =
  ctx.seqUnit(subtypeDir(left, right, dir), ins)

/** Constrain a type to be a subtype of another type in a context. */
def subtype(sub: Type, sup: Type)(using ctx: SubContext): SubClauses =
  try
    withSearchSession: operation =>
      val scoped = if config.opaqueClosedClasses then observeFamilies(sub, sup)(using operation)
        else operation
      val active = if config.provenancePolicy != ProvenancePolicy.Off &&
          scoped.trail.roots.isEmpty then
        scoped.mapTrail(_.copy(roots = Some(scoped.typeVarDecls.map(_.var_).toSet)))
      else scoped
      active.trail.search.foreach(_.enter(sub, sup)(using active))
      subtypeWithDebug(subtypeTrail(_, _)(using active))(using active)(sub, sup)
  catch
    case error: TypeError =>
      error.addStep(SubtypingJudgment(sub, sup))
      throw error

/** Let a marked tag expose its family in the current Boolean judgment. Descending into a field,
 *  arrow, or a guard can reveal a separate observation in the corresponding subproof. */
private def observeFamilies(sub: Type, sup: Type)(using ctx: SubContext): SubContext =
  /** Collect observations without scanning inside unrelated type constructors. */
  def collect(type_ : Type, families: Set[ClassVar]): Set[ClassVar] = type_ match
    case TClass(_, Some(family)) => families + family
    case TNeg(body) => collect(body, families)
    case TJointType(_, left, right) => collect(right, collect(left, families))
    case TConstrained(body, _) => collect(body, families)
    case _ => families
  val previous = ctx.trail.observedFamilies
  val observed = collect(sup, collect(sub, previous))
  if observed eq previous then ctx else ctx.mapTrail(_.copy(observedFamilies = observed))

/** Implementation of `subtype` with the trail of the judgments in progress (see `SubtypingTrail`).
 *
 *  A judgment that repeats a judgment in progress is answered according to the rule that resolves
 *  the judgment in progress:
 *  - When a flexible variable is bounded, its pending bound is visible while checking its
 *    opposite bounds (see `subtypeFlexVar`). The hypothesis rule discharges a repeat if the
 *    current bounds imply it. If opening a binder revisits the goal before a bound was
 *    asserted, required solving can still assert and propagate the missing bound. Other
 *    unsupported repeats cut this proof path.
 *  - Otherwise, the judgment in progress is resolved through the bounds of rigid variables, and
 *    repeats because these bounds form a cycle. Discharging it would assume the judgment in order
 *    to derive it, which is unsound: `A ≤ Str` does not follow from `A ≤ B ∨ Str` and
 *    `B ≤ A ∨ Str`, which `A = B = Int` satisfies. No derivation goes through the cycle, so the
 *    repeated judgment fails, and the search goes on to its next alternative, as the Lean
 *    mechanization does on the exact repeats of its trail. */
def subtypeTrail(sub: Type, sup: Type)(using ctx: SubContext): SubClauses =
  if ctx.trail.contains(sub, sup) then
    ctx.trail.search.foreach(session => session.exactRepeats += 1)
    val flexible = sub.lookupVar.exists(_.isFlex) || sup.lookupVar.exists(_.isFlex)
    val entailed = flexible &&
      (holdsByCurrentBound(sub, sup) || holdsByCurrentBound(sup.negate(), sub.negate()))
    debugTrail(sub, sup, entailed)
    if flexible && !entailed then
      return assertRepeatedBound(sub, sup)
    if !flexible then
      throw TypeError(Some(
        s"Judgment ${sub} ≤ ${sup} repeats a judgment in progress through a cycle of bounds."
      ))
    return SubClauses.empty

  val trail = ctx.trail.add(sub, sup)
  if config.provenancePolicy != ProvenancePolicy.Off &&
      (sub.lookupVar.isDefined || sup.lookupVar.isDefined) then
    // Immediate proofs do not need a search cut, even if their abstract key collides.
    if holdsByAtoms(sub, sup) || (config.hypothesis && ctx.hypotheses.contains(sub, sup)) then
      return SubClauses.empty
    val session = ctx.trail.search.getOrElse(
      throw IllegalStateException("Provenance search requires an operation session"))
    val key = ProvenanceKey(sub, sup, ctx.trail.roots.getOrElse(
      throw IllegalStateException("Provenance search requires input-variable anchors")))
    // Truncated syntax can collide during finite descent. Retaining the latest smaller pair
    // prevents alternating indefinitely among different subterms of an earlier ancestor.
    trail.previousAt(key).foreach: previous =>
      session.abstractRepeats += 1
      if config.provenancePolicy == ProvenancePolicy.Cut &&
          !syntaxDescends((sub, sup), previous) then
        session.cuts += 1
        throw SearchInconclusive("a variable-bound search repeats up to provenance")
    subtypeImpl(sub, sup)(using ctx.mapTrail(_ =>
      trail.copy(provenanceKeys = trail.provenanceKeys.updated(key, (sub, sup)))))
  else
    subtypeImpl(sub, sup)(using ctx.mapTrail(_ => trail))

/** Required solving may reach a flexible goal through a binder before a bound has been
 *  asserted. Record the obligation itself and check it against the opposite bounds. Retrying
 *  this assertion can revisit the same goal, so only a visible bound can discharge it then.
 *  A read-only query can decline at the first unsupported repeat. */
private def assertRepeatedBound(sub: Type, sup: Type)(using ctx: SubContext): SubClauses =
  val goal = (sub, sup)
  if ctx.trail.checking.isDefined || ctx.trail.containsRetry(goal) then
    if config.checkSharing != CheckSharing.Off then ctx.trail.search.foreach(_.inconclusiveEvents += 1)
    throw SearchInconclusive("a repeated flexible goal has no matching bound")
  val scoped = ctx.mapTrail(t => t.copy(retryBounds = t.retryBounds + goal))
  val (lhs, rhs) = if sub.isFlexVar || sup.isFlexVar then goal else (sup.negate(), sub.negate())
  flexibleBound(lhs, rhs)(using scoped).getOrElse(
    throw IllegalStateException("repeated flexible judgment has no flexible endpoint"))

/** The effective upper bound entails each conjunct, and the lower bound entails each disjunct.
 *  Read through the current scope, which can temporarily mask a variable's own bounds. */
private def holdsByCurrentBound(sub: Type, sup: Type)(using ctx: SubContext): Boolean =
  /** Match a variable's bound or any of its components in this direction. */
  def hasBound(t: Type, dir: Direction, other: Type): Boolean = t match
    case TVar(x) =>
      val current = x.bound(dir)
      sameTypeSyntax(current, other) ||
        current.exactComponents(dir.jointMode).exists(sameTypeSyntax(_, other))
    case _ => false
  hasBound(sub, Direction.Sub, sup) || hasBound(sup, Direction.Super, sub)

/** A proof through a scoped guard needs no new bounds, so it subsumes a conditional solution
 *  from the ordinary rules. Check the guard in the incoming context, before adding those bounds. */
def subtypeImpl(sub: Type, sup: Type)(using ctx: SubContext): SubClauses =
  if !config.hypothesis || ctx.trail.checkingGuardLink || !ctx.hypotheses.nonEmpty then
    return subtypeRules(sub, sup)
  val clauses =
    try subtypeRules(sub, sup)
    catch
      case error: TypeError =>
        if holdsThroughGuards(sub, sup) then return SubClauses.empty else throw error
  if clauses.elems.isEmpty then clauses
  else
    try if holdsThroughGuards(sub, sup) then SubClauses.empty else clauses
    catch
      case error: SearchInconclusive if !error.global => clauses

/** Implementation of the ordinary subtyping rules. */
private def subtypeRules(sub: Type, sup: Type)(using ctx: SubContext): SubClauses =

  // A judgment that holds by its atoms and the hypotheses holds (see `holdsByAtoms`).

  if holdsByAtoms(sub, sup) then
    return SubClauses.empty

  // A judgment that is assumed holds, by the hypothesis rule (see `assume`).

  if config.hypothesis && ctx.hypotheses.contains(sub, sup) then
    return SubClauses.empty

  // Normalize negation types.

  sub match
    case TNeg(sub) =>
      sub.negateStep() match
        case Some(sub) =>
          return subtype(sub, sup)
        case _ =>
    case _ =>

  sup match
    case TNeg(sup) =>
      sup.negateStep() match
        case Some(sup) =>
          return subtype(sub, sup)
        case _ =>
    case _ =>

  // Subtype negation types

  (sub, sup) match
    case (TNeg(sub), TNeg(sup)) =>
      return subtype(sup, sub)
    case _ =>

  sup match
    case TNeg(sup) if areDisjointConstructors(sub, sup) =>
      return SubClauses.empty
    case _ =>

  // A negation on one side only is moved to the other side by contraposition: `σ ≤ ¬τ` iff
  // `τ ≤ ¬σ`, and `¬τ ≤ σ` iff `¬σ ≤ τ`, both derivable from the negation and double negation
  // rules. Contraposition is applied when the negated type is a binder type (a universal or
  // constrained type), which the binder rules below only decompose when it is not negated: after
  // contraposition, the binder is decomposed and its negation disappears.

  // Contraposition is not applied to any negation, as it alone would loop between `σ ≤ ¬τ` and
  // `τ ≤ ¬σ`. For the same reason, if the other side is itself a binder type, it is decomposed
  // first rather than turned into a negated binder type by contraposition.

  // Notably, these rules derive the rules of constraining types, which are encoded as negated
  // constrained types `¬({c} ⟹ ¬τ)` (see `makeConstrainingType`):
  // - Solving `c` and `σ ≤ τ` suffices for `σ ≤ ¬({c} ⟹ ¬τ)`. An empty source also suffices.
  // - `¬({c} ⟹ ¬τ) ≤ σ` iff `¬σ ≤ ({c} ⟹ ¬τ)`, that is, `τ ≤ σ` assuming `c`.

  // These rules come before the flexible variable rules, so that the constraining type in a
  // flexible variable bound is decomposed rather than kept whole. Placing them after the flexible
  // variable rules, with the constrained type rules, makes inferred types larger.

  // Introduce a right constraining type by solving its guard and comparing the original subtype
  // with the negated body. Each nested guard is then exposed in the same direction. Splitting
  // ¬(A ∧ B) between guards can lose the proof that needs A and B together.
  // A universal moved to the left is instantiated after the invertible rules, once per operand
  // of a right intersection.

  sub match
    case TNeg(subBody) if subBody.isBinder =>
      return sup match
        case sup: TUniv =>
          subtypeUnivSup(sub, sup)
        case sup: TConstrained =>
          subtypeConstrainedSup(sup, sub)
        case _ =>
          subtype(sup.negate(), subBody)
    case _ =>

  sup match
    case TNeg(supBody) if supBody.isBinder =>
      return sub match
        case sub: TUniv =>
          subtypeUnivSub(sub, sup)
        case sub: TConstrained =>
          subtypeConstrainedSub(sub, sup)
        case _ =>
          supBody match
            case supBody: TConstrained =>
              /** Introduce the receipt while retaining the whole source. */
              def pay(using SubContext): SubClauses =
                withSolvedGuard(supBody.constraint)(subtype(sub, supBody.body.negate()))
              sub match
                case TField(_, value) =>
                  // Either the receipt is established or the required field has no value.
                  ctx.any(pay, subtype(value, TBot))
                case _ => pay
            case _ =>
              subtype(supBody, sub.negate())
    case _ =>

  // A negated flexible variable on one side only is also moved to the other side by
  // contraposition, so that the variable is bounded by the flexible variable rules below:
  // `¬α ≤ τ` iff `¬τ ≤ α`, and `τ ≤ ¬α` iff `α ≤ ¬τ`.

  // This rule does not apply when the other side is a binder type, which the binder rules below
  // decompose first, since contraposition would turn it into a negated binder type, which the
  // rules above would then contrapose back. It does not apply either when the other side is a
  // flexible variable, which the flexible variable rules below bound by the negated variable,
  // since contraposition would turn it into a negated flexible variable, which this rule would
  // then contrapose back.

  (sub, sup) match
    case (TNeg(TVar(subVar)), _) if subVar.isFlex && !sup.isBinder && !sup.isFlexVar =>
      return subtype(sup.negate(), TVar(subVar))
    case (_, TNeg(TVar(supVar))) if supVar.isFlex && !sub.isBinder && !sub.isFlexVar =>
      return subtype(TVar(supVar), sub.negate())
    case _ =>

  // Subtyping of top and bottom types.

  if sub.is[TBot] then
    return SubClauses.empty

  if sup.is[TTop] then
    return SubClauses.empty

  // Subtype of equal type variables, independently of their kind.

  (sub, sup) match
    case (TVar(sub), TVar(sup)) if sub == sup =>
      return SubClauses.empty
    case _ =>

  // Subtyping of flexible type variables.

  flexibleBound(sub, sup) match
    case Some(clauses) => return clauses
    case None => ()

  // Expand transparent rigid aliases before structural decomposition, so that rules under the
  // alias (notably right universal introduction) govern the whole judgment.

  // TODO: Investigate this block.

  (sub, sup) match
    case (TVar(sub), _) if sub.isRigid && sub.hasEqualBounds =>
      return subtype(sub.upperBound, sup)
    case (_, TVar(sup)) if sup.isRigid && sup.hasEqualBounds =>
      return subtype(sub, sup.lowerBound)
    case (_, _) =>

  sub match
    case scheme: TUniv =>
      withAlternative(subtypeProjectedInstance(scheme, sup), preferDischarged = true)(
        subtypeBinders(sub, sup))
    case _ => subtypeBinders(sub, sup)

/** Compare universals after transparent aliases expose the whole target. */
private def subtypeBinders(sub: Type, sup: Type)(using ctx: SubContext): SubClauses =
  (sub, sup) match
    // Each quantified target may require its own source instance and carrier assumptions.
    case (_: TUniv, TJointType(JointMode.Inter, l: TUniv, r: TUniv)) =>
      return ctx.all(subtype(sub, l), subtype(sub, r))
    case _ =>
  sub match
    case scheme: TUniv =>
      leastCarrierInstances(scheme) match
        case Some(instances) =>
          return try subtype(instances.primary, sup)
          catch
            case original: TypeError =>
              val other = instances.alternative().getOrElse(throw original)
              try subtype(other, sup)
              catch case _: TypeError => throw original
        case None =>
    case _ =>

  // Introduce right universal variables before decomposing the subtype. This keeps a single
  // arbitrary instance in scope for every conjunctive branch of the same judgment.

  sup match
    case sup: TUniv =>
      // The whole polymorphic target can itself be an impredicative witness. Introducing its
      // variables first hides that witness, even though right introduction remains sound.
      sub match
        case sub: TUniv =>
          return withAlternative(subtypeTargetInstance(sub, sup))(subtypeUnivSup(sub, sup))
        case _ =>
      return subtypeUnivSup(sub, sup)
    case _ =>

  // Assume the constraint of a right constrained type before decomposing the subtype as well:
  // `τ ≤ {c} ⟹ σ` iff `τ ≤ σ` assuming `c`, which loses no derivation, so that the constraint is
  // assumed once for every branch of the same judgment.

  // This rule comes before the choice rules and the rules of rigid variables, which are not
  // invertible, and depend on the assumed bounds: choosing an operand of the subtype first explores
  // `(A → C) ∧ (B → C) ≤ {α ≤ A ∨ B} ⟹ α → C` as `A → C ≤ {α ≤ A ∨ B} ⟹ α → C` or
  // `B → C ≤ {α ≤ A ∨ B} ⟹ α → C`, which both fail, and replacing a rigid subtype by its upper
  // bound first explores `α ≤ {α ≤ Int} ⟹ Int` as `⊤ ≤ {α ≤ Int} ⟹ Int`. This is also the order of
  // the paper, in which `C-ConstredR` is attempted with `C-ForallR`, before `C-VarBound` and
  // `C-JointAny`.

  // An operand of the subtype that is equal to the constrained type is thus not compared to it after
  // a choice rule, but by the check of its atoms that precedes all the rules (see `holdsByAtoms`).

  sup match
    case sup: TConstrained =>
      return subtypeConstrainedSup(sup, sub)
    case _ =>

  // An identity-bodied universal admits the target itself as an explicit instance. Check its
  // guards before exposing a rigid target or choosing one branch of a target union.
  sub match
    case sub: TUniv =>
      withAlternative(subtypeCarrierTarget(sub, sup)):
        withAlternative(subtypeTargetInstance(sub, sup))(subtypeStructural(sub, sup))
    case _ => subtypeStructural(sub, sup)

/** Apply structural and bound-lookup rules after primitive and right-binder rules. */
private def subtypeStructural(sub: Type, sup: Type)(using ctx: SubContext): SubClauses =

  // A flexible operand bounds the whole Boolean clause. Choosing a single intersection/union
  // branch instead can lose solutions where two nonempty types are disjoint or cover a target.
  isolateFlexibleClause(sub, sup) match
    case Some(constraint) => return subtypeConstraint(constraint)
    case None =>

  // Subtyping of union and intersection types.

  // The invertible rules are applied first, on both sides: a left union and a right intersection
  // are each decomposed in two judgments that must both hold, which loses no derivation (see
  // `splitAll`).

  // Related nominal instances share the same parameter positions. Compare those parameters
  // before splitting a closed family, which would repeat the same obligations for its variants.
  (sub, sup) match
    case (ClassType(left, leftArgs), ClassType(right, rightArgs))
        if (leftArgs.nonEmpty || rightArgs.nonEmpty) && left.isSubClass(right) =>
      val leftDecl = ctx.getClassDef(left)
      val rightDecl = ctx.getClassDef(right)
      if rightArgs.isEmpty && leftDecl.parameters.size == leftArgs.size then
        return SubClauses.empty
      if rightArgs.nonEmpty && rightArgs.size == rightDecl.parameters.size &&
          (leftArgs.isEmpty || leftArgs.size == leftDecl.parameters.size) then
        val inherited = if leftDecl.parameters.isEmpty then rightArgs.map(_ => TBot)
          else nominalArguments(leftDecl, leftArgs)
        return inherited.zip(rightArgs).foldLeft(SubClauses.empty):
          case (clauses, (lower, upper)) => subtypeSeq(lower, upper, clauses)
    case _ =>

  sub.splitAll(Polarity.Negative, sup) match
    case Some(subLeft, subRight) =>
      return ctx.all(
        subtype(subLeft,  sup),
        subtype(subRight, sup),
      )
    case _ =>

  // Two lambda types are compared as they are, before the supertype is decomposed. Decomposing it
  // is only useful to a subtype that may use a different operand or instance for each of its parts,
  // which a single lambda type cannot: `τ → σ ≤ (τ₁ ∨ τ₂) → ρ` iff `τ₁ ∨ τ₂ ≤ τ` and `σ ≤ ρ`.

  // Decomposing the supertype first would compare the other components of the lambda types once
  // per part, and replace the rigid variables that it is decomposed through by their bound: e.g.
  // given an upper bound `A ∨ B` of `α`, `β → C ≤ α → C` would require `A ∨ B ≤ β` rather than
  // `α ≤ β` from a flexible variable `β`.

  (sub, sup) match
    case (sub: TLam, sup: TLam) =>
      return subtypeLam(sub, sup)
    case _ =>

  sup.splitAll(Polarity.Positive, sub) match
    case Some(supLeft, supRight) =>
      return ctx.all(
        subtype(sub, supLeft),
        subtype(sub, supRight),
      )
    case _ =>

  // The choice rules are applied last, on what the invertible rules cannot decompose: a right union
  // and a left intersection are each decomposed in two judgments of which either may hold, and which
  // forget the other operand (see `splitAny`).

  // Right intersections are thus split before right unions. Splitting right unions first would
  // distribute them over the intersection: `τ ≤ (σ₁ ∨ σ₂) ∧ σ₃` would be explored as `τ ≤ σ₁ ∧ σ₃`
  // or `τ ≤ σ₂ ∧ σ₃`. This is exponential in the number of unions of the intersection, which
  // notably makes checks against intersections of unions of constraining types time out (e.g.
  // `foo(1, 1) as Int` in `ctmlFlowWeirdMatch.mls`). It also prevents `joinMerge` from merging the
  // unions, so that `⊤ ≤ (A ∨ ¬A) ∧ (B ∨ ¬B)` fails.

  // A subtype that is split between the operands of a right union is derived by cases on a class of
  // the union, only once the choice of a single operand fails (see `subtypeCases`).

  sup.splitAny(Polarity.Positive) match
    case Some(supLeft, supRight) =>
      return joinMerge(supLeft, supRight) match
        case Some(sup) =>
          subtype(sub, sup)
        case None =>
          lazy val dataTarget = firstOrderData(supLeft) && firstOrderData(supRight)
          splitGuardedSource(sub, sup, dataTarget).getOrElse:
            try ctx.any(subtype(sub, supLeft), subtype(sub, supRight))
            catch case error: TypeError => subtypeCases(sub, sup, error)
    case _ =>

  sub.splitAny(Polarity.Negative) match
    case Some(subLeft, subRight) =>
      return meetMerge(subLeft, subRight) match
        case Some(sub) =>
          subtype(sub, sup)
        case None =>
          splitGuardedSource(sub, sup, firstOrderData(sup)).getOrElse:
            ctx.any(subtype(subLeft, sup), subtype(subRight, sup))
    case _ =>

  // Subtyping of rigid type variables.

  (sub, sup) match
    case (TVar(sub), TVar(sup)) if sub.isRigid && sup.isRigid =>
      return subtypeRigidVars(sub, sup)
    case (TVar(sub), _) if sub.isRigid =>
      return subtype(sub.upperBound, sup)
    case (_, TVar(sup)) if sup.isRigid =>
      return sub match
        case g: TConstrained if checkConstraint(g.constraint) => subtype(g.body, TVar(sup))
        case _ => subtype(sub, sup.lowerBound)
    case (_, _) =>

  // Subtyping of left constrained types.

  // The right constrained types are decomposed first (see above), so that the left constraint
  // (which must be solvable) may be solved using the assumptions of the right constraint (which may
  // not be solvable).

  sub match
    case sub: TConstrained =>
      return subtypeConstrainedSub(sub, sup)
    case _ =>

  // Subtyping of universal types.

  sub match
    case sub: TUniv =>
      return subtypeUnivSub(sub, sup)
    case _ =>

  // Subtyping of class type variables.

  (sub, sup) match
    case (TClass(sub, _), TClass(sup, _)) if sub.isSubClass(sup) =>
      return SubClauses.empty
    case _ =>

  // Immutable fields are covariant. Two requirements on the same field are disjoint when their
  // payloads are disjoint; a negated field also permits the field to be absent.

  (sub, sup) match
    case (ClassType(tag, arguments), TField(name, supValue))
        if arguments.isEmpty || ctx.getClassDef(tag).parameters.size == arguments.size =>
      nominalField(tag, arguments, name) match
        case Some(subValue) => return subtype(subValue, supValue)
        case None =>
    case (TField(left, subValue), TField(right, supValue)) if left == right =>
      return subtype(subValue, supValue)
    case (TField(left, subValue), TNeg(TField(right, supValue))) if left == right =>
      return subtype(subValue, TNeg(supValue))
    case _ =>

  // Subtyping of tuple types.

  (sub, sup) match
    case (sub: TTuple, sup: TTuple) =>
      return subtypeTuple(sub, sup)
    case _ =>

  // Subtyping of type applications.

  (sub, sup) match
    case (sub: TApp, sup: TApp) =>
      return subtypeApp(sub, sup)
    case _ =>

  // A record with an impossible required field has no inhabitants at any target type.
  sub match
    case TField(_, value) => return subtype(value, TBot)
    case _ =>

  throw TypeError()

/** Open a guarded conjunct before a choice would discard a source or target operand. For each
 *  target T, B ∧ R ≤ T and either g or R ≤ T suffice to derive (g ⇒ B) ∧ R ≤ T.
 *  Keep T even when a rigid lower bound exposed its union. Joining the guard and sibling
 *  solutions preserves both alternatives for the caller's flexible variables.
 *
 *  A target binder can supply an assumption within one arm. In that case open only guards
 *  already entailed by the incoming context, and otherwise let the target introduce its binder. */
private def splitGuardedSource(sub: Type, sup: Type, dataTarget: => Boolean)
    (using ctx: SubContext): Option[SubClauses] =
  lazy val data = dataTarget
  /** A proof query at every conjunct can repeatedly enter the same recursive bounds.
   *  For nested guards use the clause's non-recursive closure test. */
  def available(g: TConstrained): Boolean = data || (sub match
    case _: TConstrained => checkConstraint(g.constraint)
    case _ => g.constraint.dir match
      case Direction.Sub => holdsByAtoms(g.constraint.left, g.constraint.right)
      case Direction.Super => holdsByAtoms(g.constraint.right, g.constraint.left))
  guardedOperand(sub, available).map: (guard, rest) =>
    val opened = makeJointType(JointMode.Inter, guard.body, rest)
    if data then
      ctx.all(subtype(opened, sup),
        ctx.any(subtypeConstraint(guard.constraint), subtype(rest, sup)))
    else subtype(opened, sup)

/** Recognize positive data targets through immutable fields, pairs, Boolean joints and the
 *  lower bounds exposed by right rigid lookup. Revisiting a bound closes the syntax traversal. */
private def firstOrderData(t: Type, seen: Set[TypeVar] = Set.empty)(using SubContext): Boolean =
  t match
    case TTop | TBot | _: TClass => true
    case TField(_, value) => firstOrderData(value, seen)
    case TTuple(l, r) => firstOrderData(l, seen) && firstOrderData(r, seen)
    case TJointType(_, l, r) => firstOrderData(l, seen) && firstOrderData(r, seen)
    case TVar(v) if v.isRigid => seen(v) || firstOrderData(v.lowerBound, seen + v)
    case _ => false

/** Extract one constrained operand of an intersection, retaining every sibling. Equal rigid
 *  bounds expose an alias exactly. An acyclic lookup keeps its expansion finite in the
 *  recursive subgoals, where the other operands of the intersection remain present. */
private def guardedOperand(t: Type, accept: TConstrained => Boolean)
    (using SubContext): Option[(TConstrained, Type)] = t match
  case guard: TConstrained if accept(guard) => Some((guard, TTop))
  case TJointType(JointMode.Inter, l, r) =>
    guardedOperand(l, accept).map((g, rest) => (g, makeJointType(JointMode.Inter, rest, r)))
      .orElse:
        guardedOperand(r, accept).map((g, rest) => (g, makeJointType(JointMode.Inter, l, rest)))
  case TVar(v) if v.isRigid && v.hasEqualBounds && v.isAcyclicLookup(Polarity.Negative) =>
    guardedOperand(v.upperBound, accept)
  case _ => None

// Flexible type variables.

/** Record and propagate a bound when a judgment has a flexible variable as an endpoint. */
private def flexibleBound(sub: Type, sup: Type)(using SubContext): Option[SubClauses] =
  (sub, sup) match
    case (TVar(x), TVar(y)) if x.isFlex && y.isFlex => Some(subtypeFlexVars(x, y))
    case (TVar(x), _) if x.isFlex => Some(subtypeFlexVar(x, sup, Direction.Sub))
    case (_, TVar(x)) if x.isFlex => Some(subtypeFlexVar(x, sub, Direction.Super))
    case _ => None

/** Constrain a type variable to be subtype of another type variable. */
def subtypeFlexVars(sub: TypeVar, sup: TypeVar)(using ctx: SubContext): SubClauses =
  // The constraint `α ≤ β` is recorded as a bound of the variable of the higher level, so that the
  // bound does not mention a variable above the level of its own variable. It is checked by
  // constraining the other variable against the opposite bound of this variable: `α ≤ U_β` for a
  // new lower bound `α` of `β`, and `L_α ≤ β` for a new upper bound `β` of `α`. Both check
  // `L_α ≤ U_β` and propagate the bound to the other variable (see `subtypeFlexVar`). No other
  // constraint follows from `α ≤ β`, which notably does not relate `L_β` and `U_α`.
  (Order.compare(sub.level, sup.level), ctx.compareVarLevels(sub, sup)) match
    // If both variables are equal then they are subtype.
    case (Order.Equal, Order.Equal) =>
      SubClauses.empty
    case (Order.Lesser | Order.Equal, _) =>
      val clauses = subtype(TVar(sub), sup.upperBound)
      val propagated = ctx.extend(clauses)
      val supLowerBound = join(TVar(sub), sup.lowerBound(using propagated))(using propagated)
      clauses.concat(makeBoundClauses(sup, Direction.Super, TVar(sub), supLowerBound))
    case (Order.Greater, _) =>
      val clauses = subtype(sub.lowerBound, TVar(sup))
      val propagated = ctx.extend(clauses)
      val subUpperBound = meet(TVar(sup), sub.upperBound(using propagated))(using propagated)
      clauses.concat(makeBoundClauses(sub, Direction.Sub, TVar(sup), subUpperBound))

/** Constrain a type variable to be subtype or supertype of another type. */
def subtypeFlexVar(var_ : TypeVar, type_ : Type, dir: Direction)(using ctx: SubContext): SubClauses =
  val normalized = normalizeRecursiveBound(var_, dir, type_)
  val (extrudedType, outs) = if config.extrudeVar then
    normalized.extrude(var_.level, dir.rightPol)
  else
    (normalized, SubClauses.empty)

  val scope = ctx.extend(outs)
  val bound = var_.bound(using scope)(dir)
  val oppositeBound = var_.bound(using scope)(!dir)
  // Propagation may discover another opposite bound through a recursive occurrence. That new
  // bound must see this pending assertion too: checking only the old opposite bound can leave
  // the new interval inconsistent. The assertion is returned only if propagation succeeds.
  val pending = Bound(var_, dir, extrudedType, BoundKind.Asserted)
  val (lower, upper) = if dir == Direction.Sub then (oppositeBound, extrudedType)
    else (extrudedType, oppositeBound)
  val asserted = scope.extend(pending.asSubClauses)
  val propagated = withAlternative(unpaidLowerBounds(var_, lower, upper)(using scope).map: parts =>
    parts.foldLeft(SubClauses.empty)((cs, part) => subtypeSeq(part, upper, cs)(using asserted))
  )(subtype(lower, upper)(using asserted))
  val clauses = outs.concat(propagated)
  // The new type is asserted as a bound of the variable, and its combination with the current bound
  // becomes the effective bound of the variable, so that it does not need to be recomputed whenever
  // the variable is used (see `BoundKind`).
  // Optional checks avoid reasserting bounds already implied by the context and simplify the
  // effective bound. They are an optimization, not a prerequisite for retaining an obligation.
  // Retaining a first bound is exact even if the context could prove it redundant. Avoid that
  // optional search when the old bound is the identity and propagation added no bound in this
  // direction. Mandatory opposite-bound checking precedes this optional query.
  val identity = if dir == Direction.Sub then TTop else TBot
  val firstBound = bound == identity && extrudedType != identity && !clauses.elems.exists:
    case Bound(other, otherDir, _, _) => other == var_ && otherDir == dir
    case _ => false
  // Propagated bounds may depend on the pending assertion, so redundancy is checked only
  // against the incoming context.
  if !firstBound && checkSubtypeDir(bound, extrudedType, dir)(using ctx.extend(outs)) then
    return clauses
  // Opposite-bound propagation can add same-direction obligations through contravariance.
  // The effective bound subsumes every assertion in its scope, including those new obligations.
  val propagatedBound = var_.bound(using ctx.extend(clauses))(dir)
  val effectiveBound = combine(dir.jointMode, propagatedBound, extrudedType)(using ctx.extend(clauses))

  clauses.concat(makeBoundClauses(var_, dir, extrudedType, effectiveBound))

// Rigid type variables.

/** Constrain a rigid type variable to be a subtype of another rigid type variable. */
def subtypeRigidVars(sub: TypeVar, sup: TypeVar)(using ctx: SubContext): SubClauses =
  (Order.compare(sub.level, sup.level), ctx.compareVarLevels(sub, sup)) match
    // If both variables are equal then they are subtype.
    case (Order.Equal, Order.Equal) =>
      SubClauses.empty
    case (Order.Lesser | Order.Equal, _) =>
      subtype(TVar(sub), sup.lowerBound)
    case (Order.Greater, _) =>
      subtype(sub.upperBound, TVar(sup))

/** Constrain a universal type to be a subtype of another type. */
def subtypeUnivSub(sub: TUniv, sup: Type)(using ctx: SubContext): SubClauses =
  sup match
    case target: TLam =>
      withAlternative(uncoveredArrowTarget(sub, target).map(subtype(sub, _))):
        subtypeUnivCases(sub, target).getOrElse(instantiateUnivSub(sub, sup))
    case _ => instantiateUnivSub(sub, sup)

/** Compare the quantified source by result distribution or ordinary instantiation. */
private def instantiateUnivSub(sub: TUniv, sup: Type)(using ctx: SubContext): SubClauses =
  val (variables, body) = sub.getUnivComponents
  val target = sup match
    case arrow: TLam if body.isInstanceOf[TConstrained] => liftResultBinder(arrow)
    case _ => None
  withAlternative(target.map(subtype(sub, _))):
    withAlternative(distributeForall(variables, body, sup).map(subtype(_, sup))):
      val opening = ctx.mapTrail(trail => trail.copy(
        flow = trail.flow ++ variables.map(_.provenance.root)))
      opening.withSubtypingLevel((ctx) =>
        val (instance, outs) = instantiateUniv(variables, body, TypeVarKind.Flex)(using ctx)
        subtypeSeq(instance, sup, outs)(using ctx)
      )

/** Move a returned polymorphic function's binder outside its arrow before instantiating a
 *  guarded source. A source witness shared with its guards can then depend on the arbitrary
 *  target instance. The domain stays fixed: P → ∀X.R is equivalent to ∀X.(P → R) for fresh X.
 *  Guarded carriers have their own introduction rule which keeps their assumptions in scope. */
private def liftResultBinder(target: TLam)(using SubContext): Option[TUniv] =
  /** Look through result arrows and transparent aliases for a polymorphic function. */
  def lift(t: Type, seen: Set[TypeVar]): Option[TUniv] = t match
    case scheme: TUniv if scheme.getUnivComponents._2.isInstanceOf[TLam] => Some(scheme)
    case TVar(x) if !seen(x) && x.isRigid && x.hasEqualBounds => lift(x.upperBound, seen + x)
    case TLam(param, ret) =>
      lift(ret, seen).map: scheme =>
        val fresh = newFreshVar()
        TUniv(fresh, TLam(param, scheme.body.substitute(scheme.var_, TVar(fresh))))
    case _ => None
  lift(target, Set.empty)

/** Follow target results, field payloads, guard bodies and Boolean operands to a universal.
 *  Transparent rigid aliases expose their definition. Visiting each alias once bounds the walk
 *  on shared and cyclic definitions. */
private def resultHasForall(target: Type)(using SubContext): Boolean =
  val visited = scala.collection.mutable.Set.empty[TypeVar]
  /** Search the result positions reachable from this type. */
  def visit(t: Type): Boolean = t match
    case _: TUniv => true
    case TLam(_, ret) => visit(ret)
    case TField(_, value) => visit(value)
    case TConstrained(body, _) => visit(body)
    case TJointType(_, left, right) => visit(left) || visit(right)
    case TVar(v) => visited.add(v) && v.isRigid && v.hasEqualBounds && visit(v.upperBound)
    case _ => false
  visit(target)

/** Distribute source universals across one matching constructor when its target requests or can
 *  directly receive a polymorphic result. Keep each enclosing guard and every binder it mentions
 *  outside the constructor. The domain of an arrow stays in its original scope. */
private def distributeForall(variables: List[TypeVar], source: Type, target: Type)
    (using ctx: SubContext): Option[Type] =
  val (body, guards) = source.getConstrainedComponents

  /** Preserve binder order within each scope and reconstruct the original guard chain. */
  def distribute(payload: Type, fixed: Set[TypeVar])(wrap: Type => Type): Option[Type] =
    val (outer, inner) = variables.partition(fixed ++ guards.flatMap(_.getVars))
    Option.when(inner.nonEmpty):
      val distributed = wrap(inner.foldRight(payload)(TUniv.apply))
      val guarded = guards.foldRight(distributed)((g, t) => TConstrained(t, g))
      outer.foldRight(guarded)(TUniv.apply)

  /** A bound between two variables may be recorded on either endpoint. */
  def unbounded(v: TypeVar): Boolean =
    ctx.trail.search.flatMap(_.activeReads).foreach(_.requireExactScope())
    !ctx.clauses.exists:
      case Bound(`v`, _, _, _) | Bound(_, _, TVar(`v`), _) => true
      case _ => false

  (body, target) match
    // The rewritten arrow comparison checks the argument against the original parameter
    // and lets the fresh result receive the entire independent binder prefix.
    case (TLam(param, ret), TLam(_, TVar(v))) if v.isFlex && guards.isEmpty &&
        !variables.exists(param.getVars) && unbounded(v) =>
      Some(TLam(param, variables.foldRight(ret)(TUniv.apply)))
    case (TLam(param, ret), TLam(_, wanted)) if resultHasForall(wanted) =>
      distribute(ret, param.getVars)(TLam(param, _))
    case (TField(f, value), TField(g, wanted)) if f == g && resultHasForall(wanted) =>
      distribute(value, Set.empty)(TField(f, _))
    case _ => None

/** Try an explicit instance suggested by the target. An identity result takes the target
 *  itself as its witness. For a proof query on ∀X. X → R against D → S, the argument D is
 *  already available, so it suffices to show R[D/X] ≤ S. Pay every guard at the same witness.
 *  A repeated instance leaves other proof paths available. */
private def subtypeTargetInstance(sub: TUniv, sup: Type)(using ctx: SubContext): Option[SubClauses] =
  if ctx.trail.containsInstance((sub, sup)) then return None
  val (body, guards) = sub.body.getConstrainedComponents
  val (witness, result) = (body, sup) match
    case (TVar(x), _) if x == sub.var_ => (sup, None)
    case (TLam(TVar(x), ret), TLam(domain, wanted)) if x == sub.var_ &&
        ctx.trail.checking.isDefined && carrierSubstitutionFits(List(sub.body), x, domain) =>
      (domain, Some((ret.substitute(x, domain), wanted)))
    case _ => return None
  val scoped = ctx.mapTrail(trail => trail.copy(instances = trail.instances + ((sub, sup))))
  try
    val paid = guards.reverse.foldLeft(SubClauses.empty)((clauses, guard) =>
      subtypeConstraintSeq(guard.substitute(sub.var_, witness), clauses)(using scoped))
    Some(result.fold(paid)((r, wanted) => subtypeSeq(r, wanted, paid)(using scoped)))
  catch
    case _: TypeError => None

/** Compare R = ∀X. {F(X) ≤ X} ⇒ X against a Boolean target with flexible operands.
 *  Keep the parameters of R fixed. Splitting an intersection retains R as a lower bound for
 *  each unknown. Against a union, expose W = F(R) when a target variable already has R as
 *  an upper bound. Matching its recursive position can then establish the reverse bound.
 *  The witness must pay F(W) ≤ W, including for negative layers. */
private def subtypeCarrierTarget(sub: TUniv, sup: Type)(using ctx: SubContext): Option[SubClauses] =
  (sub.body, sup) match
    case (TConstrained(TVar(x), guard), target: TJointType) if x == sub.var_ =>
      if ctx.trail.containsInstance((sub, target)) then return None
      guard.boundOf(x, Direction.Super).flatMap: layer =>
        if !carrierSyntaxFits(List(layer, target)) || !layer.getVars(x) ||
            sub.getVars.exists(_.isFlex) then None
        else if !target.getVars.exists(_.isFlex) then None
        else target.mode match
          case JointMode.Inter =>
            Some(ctx.all(subtype(sub, target.left), subtype(sub, target.right)))
          case JointMode.Union =>
            /** An upper bound already requests the carrier, possibly through a transparent alias. */
            def requestsCarrier(bound: Type): Boolean = bound match
              case TVar(v) if v.isRigid && v.hasEqualBounds => sameTypeSyntax(v.upperBound, sub)
              case t => sameTypeSyntax(t, sub)
            val requested = target.getVars.exists: v =>
              v.isFlex && ctx.getAllVarUpperBounds(v).exists(requestsCarrier)
            if !requested || !carrierSubstitutionFits(List(layer), x, sub) then None
            else
              val witness = layer.substitute(x, sub)
              Option.when(carrierSubstitutionFits(List(sub.body), x, witness)):
                val scoped = ctx.mapTrail(t => t.copy(instances = t.instances + ((sub, target))))
                val paid = subtypeConstraint(guard.substitute(x, witness))(using scoped)
                subtypeSeq(witness, target, paid)(using scoped)
    case _ => None

/** A failed alternative or local cut leaves ordinary inference available. When looking for a
 *  discharged instance, keep a candidate with residual bounds in reserve during ordinary search. */
private def withAlternative(check: => Option[SubClauses], preferDischarged: Boolean = false)
    (fallback: => SubClauses): SubClauses =
  var inconclusive: Option[SearchInconclusive] = None
  val candidate = try check
  catch
    case _: TypeError => None
    case error: SearchInconclusive if !error.global =>
      inconclusive = Some(error)
      None
  candidate match
    case Some(clauses) if !preferDischarged || !clauses.elems.exists(_.isInstanceOf[Bound]) =>
      clauses
    case _ =>
      try fallback
      catch
        case error: TypeError => candidate.getOrElse(throw inconclusive.getOrElse(error))
        case error: SearchInconclusive if !error.global => candidate.getOrElse(throw error)

/** Constrain a constrained type to be a subtype of another type. */
def subtypeConstrainedSub(constrained: TConstrained, type_ : Type)(using SubContext): SubClauses =
  withSolvedGuard(constrained.constraint)(subtype(constrained.body, type_))

/** Establish a guard and the subtyping judgment on its body in the same context.
 *
 *  A guard containing constrained types can choose between branches when it is solved. Solve the
 *  body first to supply the bounds that decide these branches: opening the guarded bounds of a
 *  polymorphic function before applying it can otherwise repeatedly join unconstrained branches.
 *  Plain guards are solved first, so that an instance's bounds are available before its body is
 *  used, notably when checking self-application. Both orders solve the guard and the body. */
private def withSolvedGuard(guard: Constraint)(body: SubContext ?=> SubClauses)
    (using ctx: SubContext): SubClauses =
  if mentionsConstrained(guard.left) || mentionsConstrained(guard.right) then
    subtypeConstraintSeq(guard, body)
  else
    ctx.seqUnit(body, subtypeConstraint(guard))

/** Check whether a type contains a constrained type, including a negated constrained type. */
private def mentionsConstrained(type_ : Type): Boolean =
  type_ match
    case _: TConstrained => true
    case _ => type_.components.exists(mentionsConstrained)

/** Constrain a constrained type to be a supertype of another type: `τ ≤ {c} ⟹ σ` iff `τ ≤ σ`
 *  assuming `c` (see `assume`). */
def subtypeConstrainedSup(constrained: TConstrained, type_ : Type)(using ctx: SubContext): SubClauses =
  ctx.assumeConstraint(constrained.constraint) match
    case Some(ctx) =>
      // The effective bounds of the body may rely on the assumed constraint, so they are removed
      // when leaving its scope, unlike the asserted bounds of the body (see `BoundKind`).
      subtype(type_, constrained.body)(using ctx).removeEffectiveBounds()
    case None =>
      // The constraint is refuted, so that the constrained type is `⊤`.
      SubClauses.empty

/** Constrain a tuple type to he a subtype of another tuple type. */
def subtypeTuple(sub: TTuple, sup: TTuple)(using ctx: SubContext): SubClauses =
  ctx.all(
    subtype(sub.left,  sup.left),
    subtype(sub.right, sup.right),
  )

/** Constrain a lambda type to be a subtype of another lambda type. */
def subtypeLam(sub: TLam, sup: TLam)(using ctx: SubContext): SubClauses =
  ctx.all(
    subtype(sup.param, sub.param),
    subtype(sub.ret,   sup.ret),
  )

/** Constrain a type application to be a subtype of another typa application. */
def subtypeApp(sub: TApp, sup: TApp)(using ctx: SubContext): SubClauses =
  ctx.all(
    subtype(sub.abs, sup.abs),
    // Arguments are covariant for now.
    subtype(sub.arg, sup.arg),
  )

/** Outcome of an optional proof query. Failure is not generally a semantic refutation, and a
 *  resource cut is never a refutation, even in a fragment with complete subtyping rules. */
enum SubtypeCheck:
  /** The solver completed the proof query. */
  case Proven
  /** The solver explored its rules and found no proof. */
  case NotProved
  /** The query was stopped before completing its search. */
  case Inconclusive

/** Run an optional proof query without conflating a search cut with a completed failure. */
def checkSubtypeResult(sub: Type, sup: Type, complement: Boolean = false)
    (using ctx: SubContext): SubtypeCheck =
  val share = config.checkSharing match
    case CheckSharing.Off => false
    case CheckSharing.Complements => complement
    case CheckSharing.All => true
  ctx.trail.search match
    case Some(session) if share && !config.debug.enabled => session.optionalChecks.check(sub, sup)
    case _ => runSubtypeCheck(sub, sup)

/** Execute an optional proof query and validate obligations on fresh witnesses. */
private[subtyping] def runSubtypeCheck(sub: Type, sup: Type)(using ctx: SubContext): SubtypeCheck =
  val checking = ctx.rigidify().mapTrail(trail =>
    trail.copy(checking = Some(trail.checking.getOrElse(CheckingBudget()))))
  val result = try
    val residual = withCheckingMode(subtype(sub, sup)(using checking))
    if hasCheckingWitnesses(residual, checking) then SubtypeCheck.Proven
    else SubtypeCheck.Inconclusive
  catch
    case _: TypeError => SubtypeCheck.NotProved
    case error: SearchInconclusive if !error.global => SubtypeCheck.Inconclusive
  if config.checkSharing != CheckSharing.Off && result == SubtypeCheck.Inconclusive then
    ctx.trail.search.foreach(_.inconclusiveEvents += 1)
  result

/** A rigid caller may still leave bounds on fresh instances. A one-sided instance admits
 *  bottom or top regardless of the other assignments. Equal, caller-scoped endpoints supply
 *  the witness itself. Returning an obligation on a caller or a rigid binder fails this check. */
private def hasCheckingWitnesses(residual: SubClauses, caller: SubContext): Boolean =
  val bounds = residual.assertedBounds
  if bounds.isEmpty then return true
  val instances = residual.typeVarDecls.filter(_.kind == TypeVarKind.Flex).map(_.var_).toSet
  val available = caller.typeVars.toSet
  bounds.groupBy(_.var_).forall: (v, requirements) =>
    val first = requirements.head
    instances(v) && !available(v) && (requirements.forall(_.dir == first.dir) ||
      (first.type_.getVars.subsetOf(available) &&
        requirements.tail.forall(b => sameTypeSyntax(b.type_, first.type_))))

/** Check whether a subtype query completes successfully, for optional simplifications. An
 *  inconclusive query leaves the operands or the asserted constraint available to the caller. */
def checkSubtype(sub: Type, sup: Type)(using ctx: SubContext): Boolean =
  checkSubtypeResult(sub, sup) == SubtypeCheck.Proven

/** Check whether a type is a subtype or supertype of another type according to a typing direction
 *  without requiring any additional constraint. */
def checkSubtypeDir(sub: Type, sup: Type, dir: Direction)(using ctx: SubContext): Boolean =
  dir match
    case Direction.Sub =>
      checkSubtype(sub, sup)
    case Direction.Super =>
      checkSubtype(sup, sub)

/** Check whether tow types are equal without requiring any additional constraint. */
def checkEqual(left: Type, right: Type)(using ctx: SubContext): Boolean =
  val a =
    checkSubtype(left, right)
  val b =
    checkSubtype(right, left)
  a && b

/** Check if a bound is satisified in the context. */
def checkBound(bound: Bound)(using ctx: SubContext): Boolean =
  given SubContext = ctx
  checkSubtypeDir(TVar(bound.var_), bound.type_, bound.dir)

/** Check whether a subtyping constraint is satisfied in the context. */
def checkConstraint(constraint: Constraint)(using ctx: SubContext): Boolean =
  checkSubtypeDir(constraint.left, constraint.right, constraint.dir)

/** Constrain a subtyping constraint to hold in a context. */
def subtypeConstraint(constraint: Constraint)(using ctx: SubContext): SubClauses =
  subtypeDir(constraint.left, constraint.right, constraint.dir)

/** Sequentially constrain a subtyping constraint to hold in a context. */
def subtypeConstraintSeq(constraint: Constraint, ins: SubClauses)(using ctx: SubContext): SubClauses =
  ctx.seqUnit(subtypeConstraint(constraint), ins)

/** Solve an unsolved constraint, raising an error if an error is found. */
def solve(clause: UnsolvedClause)(using ctx: SubContext): SubClauses =
  clause match
    case UnsolvedClause.Var(var_) =>
      SubClauses.single(TypeVarDecl(var_, TypeVarKind.Flex, None, ctx.level))
    case UnsolvedClause.Constr(constraint) =>
      subtypeConstraint(constraint)(using ctx)

/** Try to solve an unsolved constraint, returning `None` an error if an error is found. */
def trySolve(clause: UnsolvedClause)(using SubContext): Option[SubClauses] =
  try
    Some(solve(clause))
  catch
    case _: TypeError =>
      None

/** Solve an unsolved constraint, raising an error if an error is found. */
def solve(clauses: UnsolvedClauses)(using ctx: SubContext): SubClauses =
  clauses.elems.foldLeft(SubClauses.empty)((outs, clause) =>
    val outs2 = solve(clause)(using ctx.extend(outs))
    outs.concat(outs2)
  )

/** Try to solve some unsolved constraints, returning `None` an error if an error is found. */
def trySolve(clauses: UnsolvedClauses)(using ctx: SubContext): Option[SubClauses] =
  clauses.elems.foldLeft(Some(SubClauses.empty) : Option[SubClauses])((outs, clause) =>
    outs match
      case Some(outs) =>
        trySolve(clause)(using ctx.extend(outs)) match
          case Some(outs2) =>
            Some(outs.concat(outs2))
          case None =>
            None
      case None =>
        None
  )

/** Instantiate the quantified variables of a universal type with fresh variables of a given kind
 *  at the current level, and return the instance and the declarations of the fresh variables. */
def instantiateUniv(vars: List[TypeVar], body: Type, kind: TypeVarKind)(using ctx: SubContext): (Type, SubClauses) =
  val decls = ctx.declFreshVars(vars, kind)
  val instanceBody = vars.zip(decls).foldLeft(body)((body, pair) =>
    body.substitute(pair(0), TVar(pair(1).var_))
  )
  (instanceBody, SubClauses(decls.reverse))
