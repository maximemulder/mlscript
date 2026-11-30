package hkmc2.ctml.core.simplification

import hkmc2.ctml.config.config
import hkmc2.ctml.core.makeJointType
import hkmc2.ctml.core.context.*
import hkmc2.ctml.core.structural.*
import hkmc2.ctml.core.subtyping.*
import hkmc2.ctml.core.type_.impls.substitute.substitute
import hkmc2.ctml.types.*

/** Interval propagation often leaves the exact facts needed at the parameters and results of
 *  an arrow. Read them before search opens a shared quantified endpoint and loses that match. */
private[simplification] def knownSubtype(sub: Type, sup: Type)(using ctx: SubContext): Boolean =
  /** Prove subgoals from constructor variance, visible bounds and one explicit instantiation. */
  def structural(a: Type, b: Type, replay: Boolean): Boolean =
    a == TBot || b == TTop || sameTypeSyntax(a, b) || ((a, b) match
      case (TJointType(JointMode.Union, l, r), _) =>
        structural(l, b, replay) && structural(r, b, replay)
      case (_, TJointType(JointMode.Inter, l, r)) =>
        structural(a, l, replay) && structural(a, r, replay)
      case (arms @ TJointType(JointMode.Inter, _, _), TLam(param, result)) =>
        // Every arm covering the parameter supplies an upper bound on the result.
        val results = arms.getJointComponents(JointMode.Inter).collect:
          case TLam(p, r) if structural(param, p, replay) => r
        results.nonEmpty && {
          val meet = results.reduce(makeJointType(JointMode.Inter, _, _))
          structural(meet, result, replay) ||
            results.exists(l => results.exists(r => areDisjointConstructors(l, r)))
        }
      case (TLam(ap, ar), TLam(bp, br)) =>
        structural(bp, ap, replay) && structural(ar, br, replay)
      case (TField(k, v), TField(k2, w)) if k == k2 => structural(v, w, replay)
      case (TTuple(l, r), TTuple(x, y)) => structural(l, x, replay) && structural(r, y, replay)
      case (s: TUniv, _) if replay =>
        visibleBound(b, Direction.Super, s) ||
          guardInstances(s).exists(t => structural(t, b, replay = false))
      case (TConstrained(body, g), _) =>
        val (l, h) = if g.dir == Direction.Sub then (g.left, g.right) else (g.right, g.left)
        structural(l, h, replay) && structural(body, b, replay)
      case _ => visibleBound(a, Direction.Sub, b) || visibleBound(b, Direction.Super, a))
  /** A component of an effective bound already holds at this exact syntax. */
  def visibleBound(t: Type, dir: Direction, other: Type): Boolean = t match
    case TVar(v) =>
      val bound = v.bound(dir)
      sameTypeSyntax(bound, other) ||
        bound.exactComponents(dir.jointMode).exists(sameTypeSyntax(_, other))
    case _ => false
  if structural(sub, sup, replay = true) || fitsCarrier(sub, sup) then true
  else if ctx.trail.checking.isDefined then false
  else
    // Width and depth of the solver's search are unbounded. An optional projection can always
    // keep the bound when its structural proof and a short read-only query both fail.
    val limit = config.checkSteps.fold(256)(_.min(256))
    val scope = ctx.mapTrail(_.copy(checking = Some(CheckingBudget(Some(limit)))))
    checkSubtype(sub, sup)(using scope)

/** Reuse an instance visible in a retained bound. For example, match the guard F ≤ I → R
 *  against the retained F ≤ P → Q to try I = P, R = Q. Matching only proposes arguments.
 *  The caller proves the actual instantiated guard chain and its result. */
private def guardInstances(scheme: TUniv)(using ctx: SubContext): Iterator[Type] =
  val (parameters, guarded) = scheme.getUnivComponents
  val owners = parameters.toSet
  val (_, guards) = guarded.getConstrainedComponents
  /** Read candidate arguments from corresponding constructor positions. */
  def witnesses(pattern: Type, known: Type): List[(TypeVar, Type)] = (pattern, known) match
    case (TVar(x), t) if owners(x) => List(x -> t)
    case (TLam(p, r), TLam(d, c)) => witnesses(p, d) ::: witnesses(r, c)
    case (TField(k, v), TField(l, w)) if k == l => witnesses(v, w)
    case (TTuple(p, r), TTuple(d, c)) => witnesses(p, d) ::: witnesses(r, c)
    case _ => Nil
  guards.iterator.flatMap: g =>
    val facts = (g.left, g.right) match
      case (TVar(v), pattern) if !owners(v) => Some((v, g.dir, pattern))
      case (pattern, TVar(v)) if !owners(v) => Some((v, !g.dir, pattern))
      case _ => None
    facts.iterator.flatMap: (v, dir, pattern) =>
      v.bound(dir).exactComponents(dir.jointMode).iterator.flatMap: known =>
        val args = witnesses(pattern, known).toMap
        val scoped = args.keySet == owners && args.values.forall(_.getVars.intersect(owners).isEmpty)
        Option.when(scoped):
          parameters.foldLeft(guarded)((body, x) => body.substitute(x, args(x)))
