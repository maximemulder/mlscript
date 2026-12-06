package hkmc2.ctml

import org.scalatest.funsuite.AnyFunSuite

import hkmc2.ctml.core.context.*
import hkmc2.ctml.core.inference.{processLevel, widenCurriedDomain}
import hkmc2.ctml.core.simplification.*
import hkmc2.ctml.core.subtyping.*
import hkmc2.ctml.core.type_.*
import hkmc2.ctml.core.type_.impls.substitute.*
import hkmc2.ctml.core.var_.*
import hkmc2.ctml.types.*

/** Observe a simplified level or branch after fixing both caller variables. */
class SimplificationBoundaryTest extends AnyFunSuite:
  /** Endpoints in the caller's scope and the private witness in between. */
  private val a = TypeVar("A")
  private val b = TypeVar("B")
  private val x = TypeVar("X")

  /** Closed types for the caller assignments. */
  private val int = TClass(ClassVar("Int"))
  private val str = TClass(ClassVar("Str"))
  private val classes = SubContext.empty.declClass("Int", None).declClass("Str", None)
  private val inner = classes.declTypeVar(a, TypeVarKind.Flex)
    .declTypeVar(b, TypeVarKind.Flex).mapLevel(_ + 1)

  /** A ≤ X ≤ B with result X. Either the returned type or the level clauses can supply it. */
  private val interval = TUniv(x, TConstrained(
    TConstrained(TVar(x), Constraint(TVar(x), Direction.Sub, TVar(b))),
    Constraint(TVar(a), Direction.Sub, TVar(x))))

  /** Run the same solver that produces the input clauses at a level or in a branch. */
  private def solvedInterval: SubClauses = solve(interval.unwrapCtx._2)(using inner)

  /** Fix both caller variables, then check the remaining private bounds and result together. */
  private def accepts(scheme: Type, lower: Type, upper: Type, expected: Type): Boolean =
    val fixed = scheme.substitute(a, lower).substitute(b, upper)
    val (body, obligations) = fixed.unwrapCtx
    try
      val solved = solve(obligations)(using classes)
      subtypeSeq(body, expected, solved)(using classes)
      true
    catch case _: TypeError => false

  /** An interval has a witness below U exactly when A ≤ B and A ≤ U. */
  private def checkResult(scheme: Type): Unit =
    for lower <- List(int, str); upper <- List(int, str, TTop); expected <- List(int, str) do
      val admissible = (lower == upper || upper == TTop) && lower == expected
      assert(accepts(scheme, lower, upper, expected) == admissible,
        s"$scheme with A = $lower, B = $upper, result ≤ $expected")

  test("a quantified arrow can use a different instance on each member of its domain"):
    val domain = TJointType(JointMode.Union, int, str)
    val promises = TJointType(JointMode.Inter,
      TConstrained(int, Constraint(str, Direction.Super, TVar(x))),
      TConstrained(int, Constraint(TVar(x), Direction.Sub, int)))
    /** The same result promises inside a bounded arrow or one admitting arbitrary inputs. */
    def scheme(upper: Type) =
      TUniv(x, TConstrained(TLam(TVar(x), promises), Constraint(TVar(x), Direction.Sub, upper)))
    assert(scheme(domain).simplify()(using classes) == TLam(domain, int))
    assert(scheme(TTop).simplify()(using classes) != TLam(TTop, int))
    assert(scheme(domain).simplify()(using classes, NoInlineVars(Set(x))).isInstanceOf[TUniv])

  test("coverage pays every guard on a path at the same instance"):
    /** Introduce the promise for one branch of the input. */
    def arm(input: Type, result: Type): Type =
      TConstrained(result, Constraint(TVar(x), Direction.Sub, input))
    val domain = TJointType(JointMode.Union, int, str)
    val branches = TJointType(JointMode.Inter, arm(int, int), arm(str, int))
    /** Package the promises with the full input domain. */
    def bounded(promises: Type): Type =
      TUniv(x, arm(domain, TLam(TVar(x), promises))).simplify()(using classes)
    assert(bounded(arm(domain, branches)) == TLam(domain, int))
    assert(bounded(arm(int, branches)) != TLam(domain, int))
    val exhaustive = TJointType(JointMode.Inter, branches, arm(TNeg(domain), int))
    assert(TUniv(x, TLam(TVar(x), exhaustive)).simplify()(using classes) == TLam(TTop, int))
    val wider = TJointType(JointMode.Union, int, TVar(a))
    val caller = classes.declTypeVar(a, TypeVarKind.Flex)
    val clipped = TUniv(x, arm(domain, TLam(TVar(x),
      TJointType(JointMode.Inter, arm(wider, int), arm(str, int)))))
    assert(clipped.simplify()(using caller) == TLam(domain, int))
    val partial = TUniv(x, TLam(TVar(x), arm(TVar(a), int)))
    assert(partial.simplify()(using caller) != TLam(TTop, int))

  test("joint witnesses respect protected binders and overlapping nominal classes"):
    val child = TClass(ClassVar("Child"))
    val ctx = classes.declClass("Child", Some(int.var_))
    val domain = TJointType(JointMode.Union, str, child)
    val lower = Constraint(TVar(b), Direction.Super, int)
    /** The Child arm uses the receipt only if its witness is below the given bound. */
    def scheme(bound: Type): TUniv =
      val receipt = TNeg(TConstrained(TNeg(child), Constraint(TVar(x), Direction.Sub, bound)))
      val upper = Constraint(TJointType(JointMode.Union, str, receipt), Direction.Super, TVar(x))
      TUniv(b, TUniv(x, TConstrained(TConstrained(TLam(TVar(x), TVar(b)), lower), upper)))
    assert(scheme(int).simplify()(using ctx) == TLam(domain, int))
    assert(scheme(TNeg(int)).simplify()(using ctx) != TLam(domain, int))
    for variable <- List(x, b) do
      assert(scheme(int).simplify()(using ctx, NoInlineVars(Set(variable))) != TLam(domain, int))

  test("level simplification retains the interval from the returned type"):
    checkResult(inner.processLevel(inner.level, interval, SubClauses.empty))

  test("level simplification retains the interval from the level clauses"):
    checkResult(inner.processLevel(inner.level, TVar(x), solvedInterval))

  test("pre-join projection retains the relationship between caller variables"):
    val branch = inner.eliminateLocalVars(solvedInterval)
    // This closed body always checks against itself, so only the residual clauses decide.
    val guarded = int.wrapCtx(branch)
    for lower <- List(int, str); upper <- List(int, str, TTop) do
      val admissible = lower == upper || upper == TTop
      assert(accepts(guarded, lower, upper, int) == admissible,
        s"$branch with A = $lower, B = $upper")

  test("level solving rejects an inconsistent interval before elimination"):
    val impossible = interval.substitute(a, int).substitute(b, str)
    intercept[TypeError](inner.processLevel(inner.level, impossible, SubClauses.empty))

  test("hoisting a returned quantifier preserves the free type of a function parameter"):
    val result = TLam(TVar(a), TUniv(a, TLam(TVar(a), TVar(a))))
    val exported = inner.processLevel(inner.level, result, SubClauses.empty)
    for arg <- List(int, str) do
      val expected = TLam(arg, TLam(int, int))
      assert(accepts(exported, arg, TTop, expected))
      assert(!accepts(exported, if arg == int then str else int, TTop, expected))

  test("a result guard on a caller survives level exit at both assignments"):
    val guard = Constraint(TVar(a), Direction.Sub, int)
    val fn = TLam(TVar(a), TConstrained(str, guard))
    for kind <- List(TypeVarKind.Rigid, TypeVarKind.Flex) do
      val caller = classes.declTypeVar(a, kind).mapLevel(_ + 1)
      val exported = caller.processLevel(caller.level, fn, SubClauses.empty)
      assert(accepts(exported, int, TTop, TLam(int, str)))
      assert(accepts(exported, str, TTop, TLam(str, TTop)))
      assert(!accepts(exported, str, TTop, TLam(str, str)))

  test("a fresh result binder cannot discharge a condition on a caller declaration"):
    val guard = Constraint(TJointType(JointMode.Union, TVar(a), TVar(x)), Direction.Sub, int)
    val fn = TLam(TVar(a), TUniv(x, TConstrained(TLam(TVar(x), TVar(x)), guard)))
    for kind <- List(TypeVarKind.Rigid, TypeVarKind.Flex) do
      val caller = classes.declTypeVar(a, kind).mapLevel(_ + 1)
      val exported = caller.processLevel(caller.level, fn, SubClauses.empty)
      assert(accepts(exported, int, TTop, TLam(int, TLam(int, int))))
      assert(accepts(exported, str, TTop, TLam(str, TTop)))
      assert(!accepts(exported, str, TTop, TLam(str, TLam(int, int))))

  test("a nested lambda retains its caller guard while opening local bounds in either order"):
    val callerGuard = Constraint(TVar(a), Direction.Sub, int)
    val localBound = Constraint(TVar(x), Direction.Super, str)
    val arrow = TLam(TTop, TVar(x))
    val expected = TUniv(x, TConstrained(TLam(TVar(a), TConstrained(arrow, callerGuard)),
      localBound))
    for guards <- List(List(callerGuard, localBound), List(localBound, callerGuard)) do
      val result = arrow.wrapCtx(List(x), guards)
      val fn = TLam(TVar(a), result)
      assert(fn.hoistCtx(returnsInferredLambda = true)(using inner) == expected)

  test("widening retains the bound's dependency on another quantified parameter"):
    val nested = ELam(None, EUnit)
    val arrow = TLam(TVar(b), TVar(b))
    val ambient = Constraint(TVar(b), Direction.Sub, int)
    for bound <- List(Constraint(TVar(a), Direction.Sub, TVar(b)),
                      Constraint(TVar(b), Direction.Super, TVar(a))) do
      val guarded = TLam(TVar(a), TConstrained(arrow, bound))
      val precise = TUniv(a, TUniv(b, TConstrained(guarded, ambient)))
      val short = TUniv(b, TConstrained(TLam(TVar(b), arrow), ambient))
      assert(widenCurriedDomain(precise, nested) == short)
      assert(widenCurriedDomain(guarded, nested) == guarded) // A belongs to the caller.

  test("split and combined upper bounds export the same curried domain"):
    val left = TField("left", int)
    val right = TField("right", str)
    val leftBound = Constraint(TVar(a), Direction.Sub, left)
    val rightBound = Constraint(right, Direction.Super, TVar(a))
    val unrelated = Constraint(TVar(b), Direction.Sub, str)
    val arrow = TLam(TTop, str)
    val nested = ELam(None, EUnit)
    /** Place the guards on the inner lambda of the inferred scheme. */
    def scheme(guards: Constraint*): Type =
      TUniv(a, TLam(TVar(a), arrow.wrapCtx(Nil, guards.toList)))
    for (first, second, meet) <- List(
        (leftBound, rightBound, TJointType(JointMode.Inter, left, right)),
        (rightBound, leftBound, TJointType(JointMode.Inter, right, left))) do
      val split = scheme(first, unrelated, second)
      val combined = scheme(unrelated, Constraint(TVar(a), Direction.Sub, meet))
      val expected = TLam(meet, TConstrained(arrow, unrelated))
      assert(widenCurriedDomain(split, nested) == expected)
      assert(widenCurriedDomain(combined, nested) == expected)

    for dependent <- List(Constraint(int, Direction.Sub, TVar(a)),
                          Constraint(TVar(a), Direction.Sub, TField("next", TVar(a)))) do
      val precise = scheme(leftBound, dependent, rightBound)
      assert(widenCurriedDomain(precise, nested) == precise)

  test("two opened sibling binders of the same name have independent witnesses"):
    val right = TUniv(x, TConstrained(TVar(x), Constraint(str, Direction.Sub, TVar(x))))
    val left = TUniv(x, TConstrained(TVar(x), Constraint(int, Direction.Sub, TVar(x))))
    val union = TJointType(JointMode.Union, left, right)
    // Opening through a guard can interleave the two binders and their guards.
    val declarations = union.hoistCtx()(using inner).unwrapCtx._2.elems.collect:
      case UnsolvedClause.Var(v) => v
    assert(declarations.size == 2 && declarations.distinct == declarations)
    val exported = inner.processLevel(inner.level, union, SubClauses.empty)
    assert(accepts(exported, int, str, TJointType(JointMode.Union, int, str)))
    assert(!accepts(exported, int, str, int))
