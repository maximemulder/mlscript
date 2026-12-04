package hkmc2.ctml.core.subtyping

import org.scalatest.BeforeAndAfterEach
import org.scalatest.funsuite.AnyFunSuite

import hkmc2.ctml.config.*
import hkmc2.ctml.core.context.*
import hkmc2.ctml.core.var_.*
import hkmc2.ctml.types.*

/** Exercise cross-state replay with sibling queries in a single search operation. */
class ValidatedCheckReplayTest extends AnyFunSuite with BeforeAndAfterEach:
  /** Use the literal trail rules to isolate the effect of the read that each test varies. */
  override def beforeEach(): Unit =
    super.beforeEach()
    resetConfig()
    config.provenancePolicy = ProvenancePolicy.Off

  /** Release this thread's configuration after the control. */
  override def afterEach(): Unit =
    try resetConfig()
    finally super.afterEach()

  /** Class used as the common target in the controls. */
  private val int = TClass(ClassVar("Int"))

  /** A class disjoint from Int. */
  private val str = TClass(ClassVar("Str"))

  /** Vary a bound or trail while retaining the same hypotheses, level and operation table. */
  private def context(vars: TypeVar*): SubContext =
    val base = SubContext.empty.declClass("Int", None).declClass("Str", None)
      .mapTrail(_.copy(search = Some(SearchSession())))
    vars.foldLeft(base)((ctx, v) => ctx.declTypeVar(v, TypeVarKind.Rigid))

  /** Add an asserted upper bound. */
  private def upper(ctx: SubContext, v: TypeVar, t: Type): SubContext =
    ctx.extend(Bound(v, Direction.Sub, t, BoundKind.Asserted))

  test("an indirect bound absent from the incoming goal decides the result"):
    val x = TypeVar("X")
    val y = TypeVar("Y")
    val xy = upper(context(x, y), x, TVar(y))
    assert(checkSubtypeResult(TVar(x), int)(using xy) == SubtypeCheck.NotProved)
    assert(checkSubtypeResult(TVar(x), int)(using upper(xy, y, int)) == SubtypeCheck.Proven)

  test("the opt-out keeps exact hits and requires execution after unrelated scope and trail changes"):
    for validated <- List(true, false) do
      val option = if validated then "replay-validated-checks" else "no-replay-validated-checks"
      applyConfigArguments(List(option))
      val x = TypeVar("X")
      val y = TypeVar("Y")
      val xi = upper(context(x, y), x, int)
      val session = xi.trail.search.get
      val sibling = upper(xi, y, str).mapTrail(_.add(TVar(y), str))
      for target <- List(int, str) do
        val expected = if target == int then SubtypeCheck.Proven else SubtypeCheck.NotProved
        /** Give each sibling the full local budget, while sharing the operation cache. */
        def run(ctx: SubContext, limit: Int = 20): (SubtypeCheck, Long) =
          val budget = CheckingBudget(Some(limit))
          val local = ctx.mapTrail(_.copy(checking = Some(budget)))
          val result = checkSubtypeResult(TVar(x), target)(using local)
          (result, budget.steps)

        val (answer, cost) = run(xi)
        assert(answer == expected)
        val steps = session.steps
        assert(run(xi) == (answer, cost))
        assert(session.steps == steps)
        assert(run(sibling) == (answer, cost))
        assert((session.steps == steps) == validated)
        assert(run(sibling, limit = 1)._1 == SubtypeCheck.Inconclusive)

  test("a proof with no bound reads still depends on the class declarations"):
    val base = context()
    val nat = TClass(ClassVar("Nat"))
    val child = base.declClass("Nat", Some(ClassVar("Int")))
    val unrelated = base.declClass("Nat", None)
    assert(checkSubtypeResult(nat, int)(using child) == SubtypeCheck.Proven)
    assert(checkSubtypeResult(nat, int)(using unrelated) == SubtypeCheck.NotProved)

  test("a pending rigid judgment reached inside a field changes the answer"):
    val x = TypeVar("X")
    val xi = upper(context(x), x, int)
    val sub = TField("v", TVar(x))
    val sup = TField("v", int)
    assert(checkSubtypeResult(sub, sup)(using xi) == SubtypeCheck.Proven)
    val sibling = xi.mapTrail(_.add(TVar(x), int))
    assert(checkSubtypeResult(sub, sup)(using sibling) == SubtypeCheck.NotProved)

  test("two completed failures can have different local costs"):
    val x = TypeVar("X")
    val xs = upper(context(x), x, str)
    val ordinaryBudget = CheckingBudget(Some(20))
    val repeatedBudget = CheckingBudget(Some(20))
    val ordinary = xs.mapTrail(_.copy(checking = Some(ordinaryBudget)))
    val pending = xs.mapTrail(_.add(TVar(x), int).copy(checking = Some(repeatedBudget)))
    assert(checkSubtypeResult(TVar(x), int)(using ordinary) == SubtypeCheck.NotProved)
    assert(checkSubtypeResult(TVar(x), int)(using pending) == SubtypeCheck.NotProved)
    assert(ordinaryBudget.steps > repeatedBudget.steps)
    val small = xs.mapTrail(_.copy(checking = Some(CheckingBudget(Some(1)))))
    assert(checkSubtypeResult(TVar(x), int)(using small) == SubtypeCheck.Inconclusive)

  test("a replayed complement supplies the parent proof's bound dependency"):
    for crossScope <- List(false, true) do
      val x = TypeVar("X")
      val y = TypeVar("Y")
      val base = context(x, y)
      val xi = upper(base, x, int)
      val sibling = if crossScope then upper(xi, y, str) else xi
      val sub = TField("v", TVar(x))
      val sup = TField("v", int)
      val whole = TJointType(JointMode.Union, TNeg(sub), sup)
      assert(checkSubtypeResult(sub, sup)(using xi) == SubtypeCheck.Proven)
      assert(checkSubtypeResult(TTop, whole)(using sibling) == SubtypeCheck.Proven)
      assert(xi.trail.search.get.optionalChecks.hits == 1)
      assert(checkSubtypeResult(TTop, whole)(using base) == SubtypeCheck.NotProved)

  test("an effective bound masks older contributions only for an effective lookup"):
    val x = TypeVar("X")
    val base = context(x)
    val effective = Bound(x, Direction.Sub, int, BoundKind.Effective)
    val source = upper(base, x, str).extend(effective)
    val sibling = base.extend(effective)
    val combined = BoundQuery(x, Direction.Sub, asserted = false)
    val asserted = BoundQuery(x, Direction.Sub, asserted = true)
    assert(combined.parts(source.clauses).toList == combined.parts(sibling.clauses).toList)
    assert(asserted.parts(source.clauses).toList != asserted.parts(sibling.clauses).toList)

  test("arbitrary clause scans in descendants require the exact incoming scope"):
    val ctx = context(TypeVar("X"))
    val session = ctx.trail.search.get
    val child = CheckReads(ctx.clauses, ctx.trail)
    session.activeReads = Some(child)
    try ctx.map(_.drop(1))
    finally session.activeReads = None
    val parent = CheckReads(ctx.clauses, ctx.trail)
    parent.inherit(child)
    assert(!parent.matchesBounds(_ => true))

  test("a child supplies inherited trail reads to its parent across local insertions and overwrites"):
    val x = TVar(TypeVar("X"))
    val y = TVar(TypeVar("Y"))
    val updated = ProvenanceKey(Vector(Vector(ProvenanceToken.Label("updated"))))
    val absent = ProvenanceKey(Vector(Vector(ProvenanceToken.Label("absent"))))
    val root = SubtypingTrail(instances = Set((x, int)), provenanceKeys = Map(updated -> (x, int)))
    val derived = root.add(x, int).copy(provenanceKeys = Map(updated -> (y, str)))
    val child = CheckReads(Nil, derived)
    child.readMember(TrailTable.Judgments, (x, int), found = true)
    child.readMember(TrailTable.Judgments, (y, str), found = false)
    child.readMember(TrailTable.Instances, (x, int), found = true)
    child.readMember(TrailTable.Retries, (x, int), found = false)
    child.readPrevious(updated, derived.provenanceKeys.get(updated))
    child.readPrevious(absent, None)
    val parent = CheckReads(Nil, root)
    parent.inherit(child)
    assert(parent.matchesTrail(root))
    assert(parent.matchesTrail(root.add(x, int).copy(provenanceKeys = Map.empty)))
    assert(!parent.matchesTrail(root.add(y, str)))
    assert(!parent.matchesTrail(root.copy(instances = Set.empty)))
    assert(!parent.matchesTrail(root.copy(retryBounds = Set((x, int)))))
    assert(!parent.matchesTrail(root.copy(provenanceKeys = Map(absent -> (x, int)))))
    assert(!parent.matchesTrail(root.copy(checkingGuardLink = true)))
