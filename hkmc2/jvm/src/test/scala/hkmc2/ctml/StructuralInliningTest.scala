package hkmc2.ctml.core.simplification

import org.scalatest.BeforeAndAfterEach
import org.scalatest.funsuite.AnyFunSuite

import hkmc2.ctml.config.*
import hkmc2.ctml.core.context.*
import hkmc2.ctml.core.subtyping.checkSubtype
import hkmc2.ctml.core.var_.*
import hkmc2.ctml.core.structural.{getDeps, getTransDeps, getVars, isAcyclicLookup, PolarVar}
import hkmc2.ctml.core.type_.impls.getVarPolarities.getVarPolarities
import hkmc2.ctml.types.*

/** Preserve recursive structural obligations when eliminating an alias in a bound. */
class StructuralInliningTest extends AnyFunSuite with BeforeAndAfterEach:
  /** Keep optional solver settings independent of other tests. */
  override def beforeEach(): Unit =
    super.beforeEach()
    resetConfig()

  /** Restore the defaults after every probe. */
  override def afterEach(): Unit =
    try resetConfig()
    finally super.afterEach()

  /** The variable whose recursive obligation must survive substitution. */
  private val owner = TypeVar("Owner")

  /** An alias of the owner, substituted inside its bound. */
  private val alias = TypeVar("Alias")

  /** Both alias bounds agree, so its substitution is valid at either variance. */
  private def context: SubContext = SubContext.empty
    .declTypeVar(owner, TypeVarKind.Flex).declTypeVar(alias, TypeVarKind.Flex)
    .extend(Bound(alias, Direction.Sub, TVar(owner), BoundKind.Asserted))
    .extend(Bound(alias, Direction.Super, TVar(owner), BoundKind.Asserted))

  test("alias substitution preserves the owner beneath every structural position"):
    val shapes: List[Type => Type] = List(
      t => TField("tail", t), t => TTuple(t, TTop),
      t => TLam(TTop, t), t => TLam(t, TTop), t => TApp(TTop, t),
      t => TNeg(t),
      t => TConstrained(TField("value", TTop),
        Constraint(t, Direction.Sub, TField("guard", TTop))))
    for direction <- Direction.values; shape <- shapes do
      val bound = Bound(owner, direction, shape(TVar(alias)), BoundKind.Asserted)
      val substituted = bound.inline(alias)(using context)
      assert(substituted.type_ == shape(TVar(owner)),
        s"Lost structural obligation: $bound became $substituted")

  test("only a direct reflexive operand is removed after substituting a mixed bound"):
    for direction <- Direction.values do
      val mode = direction.jointMode
      val bound = Bound(owner, direction,
        TJointType(mode, TVar(alias), TField("tail", TVar(alias))), BoundKind.Asserted)
      val substituted = bound.inline(alias)(using context)
      assert(substituted.type_ == TField("tail", TVar(owner)),
        s"Structural self occurrence was erased with the direct one: $substituted")

  test("a direct alias relation remains a tautological self bound after elimination"):
    for direction <- Direction.values do
      val bound = Bound(owner, direction, TVar(alias), BoundKind.Asserted)
      val substituted = bound.inline(alias)(using context)
      val identity = if direction == Direction.Super then TBot else TTop
      assert(substituted.type_ == identity)

  test("self elimination preserves a nonrecursive seed beside a direct reflexive operand"):
    val seed = TField("payload", TTop)
    for direction <- Direction.values do
      val bound = Bound(owner, direction,
        TJointType(direction.jointMode, TVar(owner), seed), BoundKind.Asserted)
      val ctx = SubContext.empty.declTypeVar(owner, TypeVarKind.Flex).extend(bound)
      assert(bound.inline(owner)(using ctx).type_ == seed)

  test("occurrences, dependencies and substitution agree under a negated or contravariant guard"):
    val lower = TClass(ClassVar("A"))
    val upper = TJointType(JointMode.Union, lower, TClass(ClassVar("B")))
    given SubContext = SubContext.empty.declClass("A", None).declClass("B", None)
      .declTypeVar(owner, TypeVarKind.Rigid).declTypeVar(alias, TypeVarKind.Flex)
      .extend(Bound(alias, Direction.Super, lower, BoundKind.Asserted))
      .extend(Bound(alias, Direction.Sub, upper, BoundKind.Asserted))

    val contexts: List[(Type => Type, Polarity)] = List(
      (t => t, Polarity.Positive),
      (t => TLam(t, lower), Polarity.Negative),
      (TNeg.apply, Polarity.Negative),
    )
    for
      dir <- Direction.values
      inLower <- List(true, false)
      (wrap, enclosing) <- contexts
    do
      /** Both spellings of the same inequality must choose the same effective bound. */
      def guarded(value: Type): Type =
        val (lo, hi) = if inLower then (value, TVar(owner)) else (TVar(owner), value)
        val guard = if dir == Direction.Sub then Constraint(lo, dir, hi)
          else Constraint(hi, dir, lo)
        wrap(TConstrained(lower, guard))

      val polarity = if inLower then enclosing else !enclosing
      val original = guarded(TVar(alias))
      assert(original.getVarPolarities(alias) == Polarities.fromPolarity(polarity))
      assert(original.getDeps(Polarity.Positive).all.filter(_.var_ == alias) ==
        Set(PolarVar(alias, polarity)))
      assert(original.inline(alias) == guarded(if polarity == Polarity.Positive then lower else upper))

  test("tuples and type applications select bounds at their declared covariance"):
    val int = TClass(ClassVar("Int"))
    val nat = TClass(ClassVar("Nat"))
    given SubContext = SubContext.empty.declClass("Int", None).declClass("Nat", Some(ClassVar("Int")))
      .declTypeVar(alias, TypeVarKind.Flex)
      .extend(Bound(alias, Direction.Super, nat, BoundKind.Asserted))
      .extend(Bound(alias, Direction.Sub, int, BoundKind.Asserted))
    val shapes: List[Type => Type] = List(
      t => TApp(t, int), t => TApp(int, t), t => TTuple(t, int), t => TTuple(int, t))
    for shape <- shapes do
      assert(checkSubtype(shape(nat), shape(int)))
      assert(!checkSubtype(shape(int), shape(nat)))
      assert(shape(TVar(alias)).inline(alias) == shape(nat))
      assert(TLam(shape(TVar(alias)), int).inline(alias) == TLam(shape(int), int))

  test("inlining a bound under a universal preserves its free variables"):
    given SubContext = context
    val body = TUniv(owner, TLam(TVar(owner), TJointType(JointMode.Union, TVar(alias), TVar(owner))))
    val result = body.inline(alias)
    assert(result.getVars == Set(owner), s"$result captured the owner of the replacement")

  test("inlining an outer binder preserves a protected inner binder"):
    val a = TypeVar("A")
    val b = TypeVar("B")
    val ctx = SubContext.empty
    val scheme = TUniv(a, TUniv(b, TLam(TVar(a), TVar(b))))
    assert(scheme.simplify()(using ctx, NoInlineVars.empty) == TLam(TTop, TBot))
    val protectedResult = scheme.simplify()(using ctx, NoInlineVars(Set(b)))
    assert(protectedResult == TUniv(b, TLam(TTop, TVar(b))))

  test("an exhausted optional proof leaves the union and the guard intact"):
    val int = TClass(ClassVar("Int"))
    given SubContext = SubContext.empty.declClass("Int", None)
    val sub = TLam(TTop, int)
    val sup = TLam(int, TTop)
    val union = TJointType(JointMode.Union, sub, sup)
    val guarded = TConstrained(int, Constraint(sub, Direction.Sub, sup))
    assert(union.simplify() == sup)
    assert(guarded.simplify() == int)
    config.checkSteps = Some(1)
    assert(union.simplify() == union)
    assert(guarded.simplify() == guarded)

  test("cycle lookup follows direct and indirect paths at their polarity and effective bound"):
    val left = TypeVar("Left")
    val right = TypeVar("Right")
    val shared = TypeVar("Shared")
    val variables = List(owner, left, right, shared)
    val diamond = variables.foldLeft(SubContext.empty)(_.declTypeVar(_, TypeVarKind.Rigid))
      .extend(Bound(owner, Direction.Sub, TJointType(JointMode.Inter, TVar(left), TVar(right)),
        BoundKind.Asserted))
      .extend(Bound(left, Direction.Sub, TField("tail", TVar(shared)), BoundKind.Asserted))
      .extend(Bound(right, Direction.Sub, TVar(shared), BoundKind.Asserted))
    val closed = diamond.extend(Bound(shared, Direction.Sub, TVar(owner), BoundKind.Asserted))
    val flipped = closed.extend(
      Bound(shared, Direction.Sub, TNeg(TVar(owner)), BoundKind.Effective))

    for scope <- List(diamond, closed, flipped); v <- variables; pol <- Polarity.values do
      val deps = v.getTransDeps(pol)(using scope)
      assert(v.isAcyclicLookup(pol)(using scope) == !deps.all.contains(PolarVar(v, pol)))
    assert(!owner.isAcyclicLookup(Polarity.Negative)(using closed))
    assert(owner.isAcyclicLookup(Polarity.Negative)(using flipped))
