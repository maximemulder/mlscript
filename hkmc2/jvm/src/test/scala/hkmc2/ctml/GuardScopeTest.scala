package hkmc2.ctml

import org.scalatest.funsuite.AnyFunSuite

import hkmc2.ctml.core.*
import hkmc2.ctml.core.simplification.simplify
import hkmc2.ctml.core.clauses.assertedBounds
import hkmc2.ctml.core.subtyping.{checkSubtypeResult, subtype, SubtypeCheck}
import hkmc2.ctml.core.structural.*
import hkmc2.ctml.core.context.extend
import hkmc2.ctml.core.var_.{declClass, declTypeVar}
import hkmc2.ctml.types.*

/** Check binder scope during guard construction and arrow simplification. */
class GuardScopeTest extends AnyFunSuite:
  /** The nonempty finite universe used only for Boolean and universal type interpretation. */
  private val universe = Set(0, 1)

  /** Every possible interpretation of one variable in this finite model. */
  private val subsets = List(Set.empty[Int], Set(0), Set(1), universe)

  /** Interpret universal types by intersecting all local assignments, preserving lexical scope. */
  private def denote(t: Type, env: Map[TypeVar, Set[Int]]): Set[Int] = t match
    case TTop => universe
    case TBot => Set.empty
    case TVar(v) => env(v)
    case TClass(ClassVar("Int"), _) => Set(0)
    case TClass(ClassVar("Str"), _) => Set(1)
    case TNeg(body) => universe -- denote(body, env)
    case TJointType(JointMode.Inter, left, right) => denote(left, env) intersect denote(right, env)
    case TJointType(JointMode.Union, left, right) => denote(left, env) union denote(right, env)
    case TUniv(v, body) => subsets.map(value => denote(body, env.updated(v, value)))
      .reduce(_ intersect _)
    case TConstrained(body, guard) =>
      val left = denote(guard.left, env)
      val right = denote(guard.right, env)
      val holds = if guard.dir == Direction.Sub then left.subsetOf(right) else right.subsetOf(left)
      if holds then denote(body, env) else universe
    case other => fail(s"Outside the finite Boolean/universal model: $other")

  test("guard movement preserves all finite valuations across shadowing binders"):
    val a = TypeVar("A")
    val b = TypeVar("B")
    val int = TClass(ClassVar("Int"))
    val str = TClass(ClassVar("Str"))
    val guards = List(
      Constraint(TVar(a), Direction.Sub, int),
      Constraint(TVar(b), Direction.Sub, str),
      Constraint(TVar(a), Direction.Super, TVar(b)),
      Constraint(TUniv(b, TVar(b)), Direction.Sub, TVar(a)))
    val bodies = List(
      TUniv(a, int), TUniv(b, str), TUniv(a, TVar(a)),
      TUniv(a, TUniv(b, TJointType(JointMode.Union, TVar(a), TVar(b)))),
      TUniv(b, TConstrained(int, Constraint(TVar(a), Direction.Sub, TVar(b)))))
    for
      body <- bodies
      first <- guards
      second <- guards
      constraining <- List(false, true)
    do
      val constraints = List(first, second)
      val rawBody = if constraining then TNeg(body) else body
      val rawGuarded = constraints.foldRight(rawBody: Type)((guard, t) => TConstrained(t, guard))
      val expected = if constraining then TNeg(rawGuarded) else rawGuarded
      val actual = if constraining then makeConstrainingType(body, constraints)
        else makeConstrainedType(body, constraints)
      for av <- subsets; bv <- subsets do
        val env = Map(a -> av, b -> bv)
        assert(denote(actual, env) == denote(expected, env),
          s"body=$body guards=$constraints constraining=$constraining env=$env actual=$actual")

  test("simplification preserves a polymorphic result under its original arrow"):
    val a = TypeVar("A")
    given SubContext = SubContext.empty.declTypeVar(a, TypeVarKind.Rigid)
    val result = TUniv(a, TLam(TVar(a), TVar(a)))
    for param <- List(TTop, TVar(a)) do
      val arrow = TLam(param, result)
      assert(arrow.simplify() == arrow)

  test("independent guards permit binder movement"):
    val a = TypeVar("A")
    val b = TypeVar("B")
    val body = TUniv(a, TVar(a))
    val guard = Constraint(TVar(b), Direction.Sub, TClass(ClassVar("Int")))
    assert(makeConstrainedType(body, List(guard)).getVars == Set(b))
    assert(makeConstrainingType(body, List(guard)).getVars == Set(b))

  test("simplifying a body may use only consequences of its guard"):
    val p = TypeVar("P")
    val q = TypeVar("Q")
    val int = TClass(ClassVar("Int"))
    val str = TClass(ClassVar("Str"))
    given SubContext = SubContext.empty.declClass("Int", None).declClass("Str", None)
      .declTypeVar(p, TypeVarKind.Flex).declTypeVar(q, TypeVarKind.Flex)
    // The outer guard holds if P ≤ Int *or* Q ≤ Str. Neither disjunct alone is entailed.
    val left = TConstrained(TBot, Constraint(TVar(p), Direction.Sub, int))
    val right = TNeg(TConstrained(TBot, Constraint(TVar(q), Direction.Sub, str)))
    val before = TConstrained(TJointType(JointMode.Inter, TVar(p), int),
      Constraint(left, Direction.Sub, right))
    val after = before.simplify()
    for pv <- subsets; qv <- subsets do
      val env = Map(p -> pv, q -> qv)
      assert(denote(after, env) == denote(before, env), s"P=$pv Q=$qv $before became $after")

  test("a universal binder shadows an ambient variable with the same name and bounds"):
    val x = TypeVar("X")
    val int = TClass(ClassVar("Int"))
    given SubContext = SubContext.empty.declClass("Int", None).declTypeVar(x, TypeVarKind.Flex)
      .extend(Bound(x, Direction.Super, int, BoundKind.Asserted))
    val before = TUniv(x, TVar(x))
    val after = before.simplify()
    assert(denote(after, Map(x -> Set(0))) == denote(before, Map(x -> Set(0))), s"$after")

  test("an unresolved instantiation cannot discharge a guard"):
    val x = TypeVar("X")
    val n = TUniv(x, TConstrained(TVar(x), Constraint(TNeg(TVar(x)), Direction.Sub, TVar(x))))
    given SubContext = SubContext.empty
    assert(denote(n, Map.empty) == universe)
    val before = TConstrained(TBot, Constraint(n, Direction.Sub, TNeg(n)))
    val after = before.simplify()
    assert(denote(after, Map.empty) == denote(before, Map.empty), s"$before became $after")
    assert(checkSubtypeResult(n, TNeg(n)) != SubtypeCheck.Proven)

  test("a repeated receipt goal records the missing bound during required solving"):
    val x = TypeVar("X")
    val a = TypeVar("A")
    val base = SubContext.empty.declTypeVar(x, TypeVarKind.Flex).declTypeVar(a, TypeVarKind.Rigid)
    val receipt = TNeg(TConstrained(TBot, Constraint(TVar(a), Direction.Sub, TBot)))
    for (sub, sup, dir) <- List((TVar(x), receipt, Direction.Sub),
        (receipt, TVar(x), Direction.Super)) do
      val ctx = base.mapTrail(_.add(sub, sup))
      assert(subtype(sub, sup)(using ctx).assertedBounds.contains(
        Bound(x, dir, receipt, BoundKind.Asserted)))

  test("one target domain pays every guard and the requested result"):
    val p = TypeVar("P")
    val q = TypeVar("Q")
    val x = TypeVar("X")
    val int = TClass(ClassVar("Int"))
    val str = TClass(ClassVar("Str"))
    val arrow = TLam(TVar(x), TVar(x))
    val base = SubContext.empty.declClass("Int", None).declClass("Str", None)
      .declTypeVar(p, TypeVarKind.Rigid).declTypeVar(q, TypeVarKind.Rigid)
    val paid = base.extend(Bound(p, Direction.Sub, int, BoundKind.Asserted))
    def guard(lower: Type, upper: Type, body: Type): Type =
      TConstrained(body, Constraint(lower, Direction.Sub, upper))
    def discharges(ctx: SubContext, source: Type, target: Type): Boolean =
      guard(source, target, str).simplify()(using ctx) == str
    val id = TUniv(x, arrow)
    val bounded = TUniv(x, guard(TVar(x), int, arrow))
    val both = TUniv(x, guard(TVar(p), TVar(x), guard(TVar(x), TVar(q), arrow)))
    assert(discharges(base, id, TLam(int, TJointType(JointMode.Union, int, str))))
    assert(!discharges(base, id, TLam(int, str)))
    assert(discharges(paid, bounded, TLam(TVar(p), TVar(p))))
    assert(!discharges(base, bounded, TLam(TVar(p), TVar(p))))
    assert(!discharges(base, bounded, TLam(str, str)))
    val bothPaid = paid.extend(Bound(q, Direction.Super, int, BoundKind.Asserted))
    assert(discharges(bothPaid, both, TLam(int, int)))
    assert(!discharges(paid, both, TLam(int, int)))

  test("a private function instance pays its field and result bounds at the same witness"):
    val x = TypeVar("X")
    val p = TypeVar("P")
    val q = TypeVar("Q")
    val int = TClass(ClassVar("Int"))
    val str = TClass(ClassVar("Str"))
    given SubContext = SubContext.empty.declClass("Int", None).declClass("Str", None)
      .declTypeVar(p, TypeVarKind.Rigid).declTypeVar(q, TypeVarKind.Rigid)
    /** Read a payload through a single field. */
    def getter(t: Type): Type = TLam(TField("f", t), t)
    /** Store the identity at its given payload type. */
    def fieldId(t: Type): Type = TField("f", TLam(t, t))
    /** Compare the quantified type to its target through the public guard simplifier. */
    def paid(source: Type, target: Type): Boolean =
      TConstrained(str, Constraint(TUniv(x, source), Direction.Sub, target)).simplify() == str
    assert(paid(getter(TVar(x)), getter(int)))
    assert(paid(getter(TVar(x)), getter(TVar(p))))
    assert(!paid(getter(TVar(x)), TLam(TField("f", int), str)))
    assert(!paid(getter(TVar(x)), TLam(TField("f", TVar(p)), TVar(q))))
    assert(paid(fieldId(TVar(x)), fieldId(TVar(p))))
    assert(!paid(fieldId(TVar(x)), TField("f", TLam(int, str))))

    val y = TypeVar("Y")
    /** Each input field fixes its own result payload. */
    def twoFields(a: Type, b: Type, left: Type, right: Type): Type =
      TLam(TField("f", a), TLam(TField("f", b),
        TJointType(JointMode.Inter, TField("l", left), TField("r", right))))
    val both = TUniv(y, twoFields(TVar(x), TVar(y), TVar(x), TVar(y)))
    assert(paid(both, twoFields(TVar(p), TVar(q), TVar(p), TVar(q))))
    assert(!paid(both, twoFields(TVar(p), TVar(q), TVar(q), TVar(p))))

  test("an enclosing universal can choose an extremum across a nested guard"):
    val a = TypeVar("A")
    val b = TypeVar("B")
    val id = TLam(TVar(b), TVar(b))
    given SubContext = SubContext.empty
    for dir <- List(Direction.Sub, Direction.Super) do
      val guard = Constraint(TVar(a), dir, TVar(b))
      val scheme = TUniv(a, TUniv(b, TConstrained(id, guard)))
      assert(scheme.simplify() == TUniv(b, id))

  test("a quantified identity has a checked witness at a higher-rank argument"):
    val a = TypeVar("A")
    val b = TypeVar("B")
    val id = TUniv(a, TLam(TVar(a), TVar(a)))
    val target = TUniv(b, TLam(id, TLam(TVar(b), TVar(b))))
    given SubContext = SubContext.empty
    assert(checkSubtypeResult(id, target) == SubtypeCheck.Proven)
    assert(TJointType(JointMode.Union, id, target).simplify() == target)

  test("a guard supports absorption in its body and requires independent evidence to leave"):
    val x = TypeVar("X")
    val int = TClass(ClassVar("Int"))
    val c = Constraint(TVar(x), Direction.Sub, int)
    val joint = TJointType(JointMode.Inter, TVar(x), int)
    for kind <- TypeVarKind.values do
      val ctx = SubContext.empty.declClass("Int", None).declTypeVar(x, kind)
      assert(joint.simplify()(using ctx) == joint)
      assert(TConstrained(joint, c).simplify()(using ctx) == TConstrained(TVar(x), c))
      val bounded = ctx.extend(Bound(x, Direction.Sub, int, BoundKind.Asserted))
      assert(TConstrained(joint, c).simplify()(using bounded) == TVar(x))

  test("a recursive upper or lower guard keeps the component that implies its sibling"):
    val x = TypeVar("X")
    val int = TClass(ClassVar("Int"))
    given SubContext = SubContext.empty.declClass("Int", None).declTypeVar(x, TypeVarKind.Flex)
    for dir <- Direction.values do
      val keep = Constraint(TVar(x), dir, int)
      // When the independent bound holds, its receipt is top and its guard with bottom is bottom.
      val condition = TConstrained(TBot, keep)
      val recursive = if dir == Direction.Sub then TNeg(condition) else condition
      for (a, b) <- List((int, recursive), (recursive, int)) do
        val joint = TJointType(dir.jointMode, a, b)
        for written <- List(Constraint(TVar(x), dir, joint), Constraint(joint, !dir, TVar(x))) do
          val expected = if written.dir == dir then keep else Constraint(int, !dir, TVar(x))
          assert(written.simplify() == expected)

  test("quantified guards preserve their meaning at all assignments in the finite model"):
    val x = TypeVar("X")
    val p = TypeVar("P")
    val int = TClass(ClassVar("Int"))
    given SubContext = SubContext.empty.declClass("Int", None).declTypeVar(p, TypeVarKind.Rigid)
    val variable = TVar(x)
    val quantified = for
      endpoint <- List(TVar(p), int, TNeg(variable))
      dir <- Direction.values.toList
      body <- List(variable, TNeg(variable))
    yield TUniv(x, TConstrained(body, Constraint(endpoint, dir, variable)))

    for lower <- quantified; upper <- quantified; target <- List(upper, TNeg(upper)) do
      val before = TConstrained(TBot, Constraint(lower, Direction.Sub, target))
      val after = before.simplify()
      for pv <- subsets do
        val env = Map(p -> pv)
        assert(denote(after, env) == denote(before, env), s"P=$pv: $before became $after")
