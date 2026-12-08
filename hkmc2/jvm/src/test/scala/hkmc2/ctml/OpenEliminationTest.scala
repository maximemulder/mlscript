package hkmc2.ctml.core.simplification

import org.scalatest.funsuite.AnyFunSuite

import hkmc2.ctml.core.clauses.*
import hkmc2.ctml.core.context.*
import hkmc2.ctml.core.inference.processLevel
import hkmc2.ctml.core.type_.wrapCtx
import hkmc2.ctml.core.structural.getVars
import hkmc2.ctml.core.subtyping.normalizeRecursiveBound
import hkmc2.ctml.core.var_.*
import hkmc2.ctml.types.*

/** Check the level and branch strategies against existential projection in a finite type model. */
class OpenEliminationTest extends AnyFunSuite:
  /** Values of disjoint classes and an immutable field that can observe a recursive bound. */
  private enum Value:
    case Integer, String, TailOfInteger

  /** All interpretations of a type variable, including the empty set and the full universe. */
  private val universe = Value.values.toSet
  private val subsets = universe.subsets().toList

  /** Fixed caller variables A and B and the only private declaration X. */
  private val a = TypeVar("A")
  private val b = TypeVar("B")
  private val x = TypeVar("X")
  private given ctx: SubContext = SubContext.empty.declClass("Int", None).declClass("Str", None)
    .declTypeVar(a, TypeVarKind.Flex).declTypeVar(b, TypeVarKind.Flex)
  private val int = TClass(ClassVar("Int"))
  private val str = TClass(ClassVar("Str"))

  /** Interpret a closed type after fixing its free variables. A false guard denotes top. */
  private def denote(t: Type, env: Map[TypeVar, Set[Value]]): Set[Value] = t match
    case TBot => Set.empty
    case TTop => universe
    case TVar(v) => env(v)
    case `int` => Set(Value.Integer)
    case `str` => Set(Value.String)
    case TField("tail", body) =>
      if denote(body, env).contains(Value.Integer) then Set(Value.TailOfInteger) else Set.empty
    case TNeg(body) => universe -- denote(body, env)
    case TJointType(JointMode.Union, l, r) => denote(l, env) union denote(r, env)
    case TJointType(JointMode.Inter, l, r) => denote(l, env) intersect denote(r, env)
    case TConstrained(body, guard) => if holds(guard, env) then denote(body, env) else universe
    case TUniv(v, body) => subsets.map(s => denote(body, env.updated(v, s))).reduce(_ intersect _)
    case other => fail(s"Type outside the finite model: $other")

  /** Check an inequality on whole sets of values. */
  private def holds(c: Constraint, env: Map[TypeVar, Set[Value]]): Boolean =
    val l = denote(c.left, env)
    val r = denote(c.right, env)
    if c.dir == Direction.Sub then l.subsetOf(r) else r.subsetOf(l)

  /** Construct a raw, scoped state so propagated endpoint inequalities cannot mask a lost bound. */
  private def clauses(bounds: Bound*): SubClauses =
    SubClauses(bounds.toList :+ TypeVarDecl(x, TypeVarKind.Flex, None, ctx.level))

  /** A residual lower bound on the named variable. */
  private def lower(v: TypeVar, t: Type): Bound = Bound(v, Direction.Super, t, BoundKind.Asserted)

  /** A residual upper bound on the named variable. */
  private def upper(v: TypeVar, t: Type): Bound = Bound(v, Direction.Sub, t, BoundKind.Asserted)

  /** Expected types admitted by at least one common witness for the result and every bound. */
  private def accepted(t: Type, outs: SubClauses, caller: Map[TypeVar, Set[Value]])
      : Set[Set[Value]] =
    val extensions = if outs.hasVar(x) then subsets.map(w => caller.updated(x, w)) else List(caller)
    val results = extensions.collect:
      case env if outs.assertedBounds.forall(c => holds(c.toConstraint, env)) => denote(t, env)
    subsets.filter(expected => results.exists(_.subsetOf(expected))).toSet

  /** Compare each available one-variable step, holding both callers fixed across the rewrite.
   *  The returned booleans record which strategies actually removed X. */
  private def check(t: Type, outs: SubClauses): (Boolean, Boolean) =
    val full = ctx.extend(outs)
    val dependencies = reachableGuardDependencies(t)(using full)
    val inline = tryInlineVar(t, x, outs, guardBoundUses(dependencies)(using full))
    val recovered = tryEliminateVar(t, x, outs)
    for (strategy, step) <- List("ordinary" -> inline, "recovered" -> recovered) do
      step.foreach: (result, remaining) =>
        assert(!remaining.hasVar(x) && !result.getVars.contains(x))
        assert(remaining.assertedBounds.forall(b => b.var_ != x && !b.type_.getVars.contains(x)))
        for av <- subsets; bv <- subsets do
          val fixed = Map(a -> av, b -> bv)
          val before = accepted(t, outs, fixed)
          val after = accepted(result, remaining, fixed)
          assert(after == before,
            s"$strategy on ($t, $outs) gave ($result, $remaining) at $fixed")
    (inline.isDefined, recovered.isDefined)

  test("one witness handles unused, positive, negative and equal mixed occurrences"):
    val mixed = TConstrained(TVar(x), Constraint(TVar(a), Direction.Sub, TVar(x)))
    val interval = clauses(lower(x, int), upper(x, TTop))
    for t <- List(TTop, TVar(x), TNeg(TVar(x))) do assert(check(t, interval)._1)
    assert(check(mixed, clauses(lower(x, int), upper(x, int)))._1)
    check(mixed, interval)

  test("raw intervals keep the lower-to-upper obligation at every caller assignment"):
    val symbolic = clauses(lower(x, TVar(a)), upper(x, TVar(b)))
    val impossible = clauses(lower(x, int), upper(x, str))
    for t <- List(TTop, TVar(x), TNeg(TVar(x))) do
      assert(check(t, symbolic)._2)
      check(t, impossible)

  test("recover relations recorded on caller variables in both directions"):
    val xx = TVar(x)
    val interval = clauses(lower(x, TVar(a)), lower(b, xx))
    assert(check(xx, interval)._2)
    val q = TypeVar("Q")
    val identity = TUniv(q, TConstrained(TVar(q), Constraint(xx, Direction.Sub, TVar(q))))
    assert(check(TTop, clauses(upper(a, identity), lower(b, identity)))._2)
    val reversed = clauses(upper(x, TVar(b)), upper(a, xx))
    assert(check(TNeg(xx), reversed)._2)
    val jointOwners = clauses(upper(a, TJointType(JointMode.Inter, xx, int)),
      lower(b, TJointType(JointMode.Union, xx, str)))
    for t <- List(TTop, xx, TNeg(xx)) do check(t, jointOwners)

  test("the result and a guard or field on a retained variable share the same witness"):
    val xx = TVar(x)
    val q = TypeVar("Q")
    val guarded = TUniv(q, TConstrained(TNeg(TVar(q)), Constraint(TVar(q), Direction.Sub, xx)))
    for t <- List(xx, TNeg(xx), guarded) do
      check(t, clauses(upper(a, TField("tail", xx)), lower(b, xx)))
      check(t, clauses(lower(a, guarded), upper(b, xx)))

  test("a witness stays free when inserted beneath a binder of the same name"):
    val t = TUniv(a, TVar(x))
    assert(check(t, clauses(lower(x, TVar(a))))._1)

  test("a recursive guard has an independent body that can supply a checked witness"):
    val xx = TVar(x)
    val guarded = TConstrained(str, Constraint(str, Direction.Sub, xx))
    assert(check(xx, clauses(lower(x, guarded)))._1)
    val dual = TNeg(TConstrained(TNeg(str), Constraint(xx, Direction.Sub, str)))
    assert(check(TNeg(xx), clauses(upper(x, dual)))._1)

  test("equal recursive bounds can have distinct witnesses at mixed occurrences"):
    val xx = TVar(x)
    // X = ((X ≤ bottom) ⇒ bottom) admits both bottom and top.
    val fixedPoint = TConstrained(TBot, Constraint(xx, Direction.Sub, TBot))
    val result = TJointType(JointMode.Inter, TNeg(xx), TJointType(JointMode.Union, xx, int))
    check(result, clauses(lower(x, fixedPoint), upper(x, fixedPoint)))
    val classesOnly = TJointType(JointMode.Union, TJointType(JointMode.Inter, xx, int),
      TJointType(JointMode.Inter, xx, str))
    val guarded = TConstrained(xx, Constraint(TVar(a), Direction.Sub, xx))
    check(guarded, clauses(lower(x, classesOnly), upper(x, classesOnly)))

  test("a repeated positive layer contracts and a negative layer can impose a second obligation"):
    for dir <- Direction.values do
      val positive = (t: Type) => TField("tail", t)
      // For the lower bound choose X = {Integer}. For the upper bound choose X = {TailOfInteger}.
      val negative = (t: Type) => if dir == Direction.Super then TField("tail", TNeg(t))
        else TNeg(TField("tail", t))
      for (layer, monotone) <- List(positive -> true, negative -> false) do
        val once = layer(TVar(x))
        val twice = layer(once)
        for (l, r) <- List((once, twice), (twice, once)) do
          val pair = TJointType(dir.jointMode, l, r)
          val actual = normalizeRecursiveBound(x, dir, pair)
          val canContract = subsets.forall: xv =>
            val env = Map(x -> xv)
            holds(Constraint(TVar(x), dir, once), env) == holds(Constraint(TVar(x), dir, pair), env)
          assert(canContract == monotone)
          assert(actual == (if canContract then once else pair))

  test("a rigid list carrier checks the element, recursive tail and variance of its generator"):
    val list = TypeVar("List")
    val nil = TClass(ClassVar("Nil"))
    val cons = TClass(ClassVar("Cons"))
    /** A concrete cell exposes both immutable fields. */
    def cell(h: Type, t: Type): Type = TJointType(JointMode.Inter, cons,
      TJointType(JointMode.Inter, TField("head", h), TField("tail", t)))
    /** Install the recursive definition as equal bounds of the rigid alias. */
    def carrier(tail: Type): SubContext =
      val layer = TJointType(JointMode.Union, nil, cell(int, tail))
      val scheme = TUniv(x, TConstrained(TVar(x), Constraint(layer, Direction.Sub, TVar(x))))
      ctx.declClass("Nil", None).declClass("Cons", None).declTypeVar(list, TypeVarKind.Rigid)
        .extend(lower(list, scheme)).extend(upper(list, scheme))
    val scope = carrier(TVar(x))
    assert(fitsCarrier(nil, TVar(list))(using scope))
    assert(fitsCarrier(cell(int, cell(int, nil)), TVar(list))(using scope))
    assert(fitsCarrier(cell(int, TVar(list)), TVar(list))(using scope))
    assert(!fitsCarrier(cell(str, nil), TVar(list))(using scope))
    assert(!fitsCarrier(cell(int, str), TVar(list))(using scope))
    assert(!fitsCarrier(nil, TVar(list))(using carrier(TNeg(TVar(x)))))

  test("recursive bounds preserve a base case and a self reference beneath a field"):
    val xx = TVar(x)
    for self <- List(xx, TField("tail", xx)) do
      val seeded = clauses(lower(x, TJointType(JointMode.Union, self, int)), upper(x, TVar(b)))
      val capped = clauses(upper(x, TJointType(JointMode.Inter, self, int)), lower(x, TVar(a)))
      for t <- List(TTop, xx, TNeg(xx)) do
        check(t, seeded)
        check(t, capped)

  test("generated combinations of raw bounds preserve every fixed caller observation"):
    val random = new scala.util.Random(76374562L)
    val leaves = Vector(TVar(x), TVar(a), TVar(b), int, str, TBot, TTop)

    /** Generate shallow types from exactly the fragment interpreted by the finite model. */
    def sample(depth: Int): Type =
      if depth == 0 || random.nextInt(3) == 0 then leaves(random.nextInt(leaves.size))
      else
        def child() = sample(depth - 1)
        random.nextInt(6) match
          case 0 => TNeg(child())
          case 1 => TField("tail", child())
          case 2 => TConstrained(child(), Constraint(child(), Direction.Sub, child()))
          case 3 => TJointType(JointMode.Union, child(), child())
          case 4 => TJointType(JointMode.Inter, child(), child())
          case _ => TVar(x)

    val owners = Vector(x, x, a, b)
    for index <- 1 to 512 do
      val bounds = List.fill(1 + random.nextInt(5)):
        val owner = owners(random.nextInt(owners.size))
        val rhs = sample(2)
        if random.nextBoolean() then lower(owner, rhs) else upper(owner, rhs)
      withClue(s"Generated state $index: ")(check(sample(2), clauses(bounds*)))

  test("packaging a private interval retains its compatibility at every caller assignment"):
    val l = TField("tail", TVar(a))
    val u = TField("tail", TVar(b))
    val outs = clauses(lower(x, l), upper(x, u))
    val original = int.wrapCtx(outs)
    val packaged = int.packageLevel(outs, ctx.level, NoInlineVars.empty)
    assert(packaged == TConstrained(int, Constraint(l, Direction.Sub, u)))
    val protectedVar = int.packageLevel(outs, ctx.level, NoInlineVars(Set(x)))
    assert(protectedVar == original)
    assert(int.packageLevel(outs, ctx.level + 1, NoInlineVars.empty) == original)
    for av <- subsets; bv <- subsets do
      val fixed = Map(a -> av, b -> bv)
      assert(denote(original, fixed) == denote(packaged, fixed))

  test("packaging discharges an unobserved positive fixed equation at each caller assignment"):
    val layer = TJointType(JointMode.Union, TVar(a), TField("tail", TVar(x)))
    val keep = upper(b, int)
    val lo = lower(x, layer)
    val hi = upper(x, layer)
    for (first, second) <- List((lo, hi), (hi, lo)) do
      val outs = clauses(first, keep, second)
      val result = TVar(a).packageLevel(outs, ctx.level, NoInlineVars.empty)
      assert(result == TVar(a).wrapCtx(clauses(keep)))
      for av <- subsets; bv <- subsets do
        val fixed = Map(a -> av, b -> bv)
        assert(denote(TVar(a).wrapCtx(outs), fixed) == denote(result, fixed))

  test("packaging retains observed, negative, quantified, and unequal recursive bounds"):
    val layer = TField("tail", TVar(x))
    val pair = clauses(upper(x, layer), lower(x, layer))
    assert(TVar(x).packageLevel(pair, ctx.level, NoInlineVars.empty) == TVar(x).wrapCtx(pair))
    assert(int.packageLevel(pair, ctx.level, NoInlineVars(Set(x))) == int.wrapCtx(pair))
    val negative = TNeg(TVar(x))
    val quantified = TField("tail", TUniv(b, TJointType(JointMode.Union, TVar(b), TVar(x))))
    for outs <- List(clauses(lower(x, layer), upper(b, layer), upper(x, layer)),
        clauses(lower(x, negative), upper(x, negative)),
        clauses(lower(x, quantified), upper(x, quantified)),
        clauses(lower(x, layer), upper(x, TField("head", TVar(x))))) do
      assert(int.packageLevel(outs, ctx.level, NoInlineVars.empty) == int.wrapCtx(outs))

  test("a join projects each sibling's local chain using only that sibling's assertions"):
    /** The guard fixes the scrutinee A. The result B has a branch-specific lower bound via
     *  two private variables. The effective bound is specific to the solver's inner scope. */
    def branch(tag: Type, first: TypeVar, second: TypeVar): SubClauses =
      SubClauses(List(
        upper(a, tag), lower(b, TVar(second)), lower(second, TVar(first)),
        lower(first, TTop).copy(kind = BoundKind.Effective), lower(first, tag),
        TypeVarDecl(second, TypeVarKind.Flex, None, ctx.level),
        TypeVarDecl(first, TypeVarKind.Flex, None, ctx.level)))
    val left = branch(int, x, TypeVar("Y"))
    val right = branch(str, TypeVar("Z"), TypeVar("W"))
    val joined = SubClauses(ctx.joinBounds(left, right))
    assert(joined.typeVarDecls.isEmpty)
    for scrutinee <- List(Value.Integer, Value.String); result <- subsets do
      val env = Map(a -> Set(scrutinee), b -> result)
      val valid = joined.assertedBounds.forall(g => holds(g.toConstraint, env))
      assert(valid == result.contains(scrutinee), s"$joined at $env")

  test("the level summarizes effective bounds while the branch exports its assertions"):
    val outs = clauses(lower(x, TTop).copy(kind = BoundKind.Effective), lower(x, int),
      lower(b, TVar(x)))
    val scheme = ctx.processLevel(ctx.level, TVar(b), outs)
    val projected = ctx.eliminateLocalVars(outs)
    for bv <- subsets do
      val env = Map(b -> bv)
      assert(denote(scheme, env) == universe)
      val valid = projected.assertedBounds.forall(g => holds(g.toConstraint, env))
      assert(valid == bv.contains(Value.Integer))

  test("forming a row for a private witness changes the join's observable assignments"):
    // Neither branch accepts B = bottom on its own. Projection before the row construction
    // gives B ≥ Int ∩ Str. Building rows for both X and B guards them by one another.
    val left = clauses(lower(x, int), lower(b, TVar(x)))
    val right = SubClauses.single(lower(b, str))
    val full = ctx.extend(left.typeVarDecls.asSubClauses)
    val rows = Direction.values.toList.flatMap: dir =>
      full.joinBoundsDir(left.assertedBounds, right.assertedBounds, dir)
    val projected = SubClauses(ctx.joinBounds(left, right))
    val fixed: Map[TypeVar, Set[Value]] = Map(b -> Set.empty)
    val before = subsets.exists(w => rows.forall(g => holds(g.toConstraint, fixed.updated(x, w))))
    val after = projected.assertedBounds.forall(g => holds(g.toConstraint, fixed))
    assert(!before && after, s"$rows --> $projected; $before --> $after")
    assert(!subsets.exists(w => left.assertedBounds.forall(g =>
      holds(g.toConstraint, fixed.updated(x, w)))))
    assert(!right.assertedBounds.forall(g => holds(g.toConstraint, fixed)))

  test("a shared bound is redundant in other guards while its own row enforces branch coverage"):
    val examples = List(
      (upper(a, int), upper(a, str), lower(b, int)),
      (lower(a, int), lower(a, str), upper(b, int)),
    )
    for (leftCase, rightCase, shared) <- examples do
      val left = List(leftCase, shared)
      val right = List(rightCase, shared)
      val original = Direction.values.toList.flatMap(dir => ctx.joinBoundsDir(left, right, dir))
      val joined = SubClauses(ctx.joinBounds(SubClauses(left), SubClauses(right))).assertedBounds
      assert(original.find(_.var_ == a).exists(_.type_.getVars.contains(b)))
      assert(joined.find(_.var_ == a).exists(row => !row.type_.getVars.contains(b)))
      for av <- subsets; bv <- subsets do
        val env = Map(a -> av, b -> bv)
        val expected = original.forall(row => holds(row.toConstraint, env))
        assert(joined.forall(row => holds(row.toConstraint, env)) == expected, s"$joined at $env")

      // Neither branch holds at this assignment. The shared bound alone is satisfied, but the
      // joined row for B requires top for a lower row, or bottom for an upper row.
      val neither = leftCase.dir match
        case Direction.Sub => Set(Value.Integer, Value.String)
        case Direction.Super => Set.empty[Value]
      val env = Map(a -> neither, b -> Set(Value.Integer))
      assert(holds(shared.toConstraint, env))
      assert(!joined.forall(row => holds(row.toConstraint, env)))
