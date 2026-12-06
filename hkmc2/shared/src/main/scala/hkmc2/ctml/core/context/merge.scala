package hkmc2.ctml.core.context

import hkmc2.ctml.core.*
import hkmc2.ctml.core.subtyping.*
import hkmc2.ctml.core.simplification.*
import hkmc2.ctml.core.clauses.*
import hkmc2.ctml.core.combine.*
import hkmc2.ctml.core.structural.{getVars, sameTypeSyntax}
import hkmc2.ctml.core.type_.*
import hkmc2.ctml.core.var_.*
import hkmc2.ctml.types.*
import hkmc2.ctml.utils.*

extension (ctx: SubContext)
  // Merge bounds

  /** Merge two lists of bounds such that they must both be satisfied. */
  def meetBounds(lefts: List[Bound], rights: List[Bound]): List[Bound] =
    // Check if each right bound is satisfied in the left bounds to remove subsumed constraints.
    val filteredRights = ctx.extend(lefts).removeSatisfiedBounds(rights)
    // Be careful to check satisfaction against the *filtered* list of constraints to not remove duplicate
    // constraints entirely.
    val filteredLefts = ctx.extend(filteredRights).removeSatisfiedBounds(lefts)
    // Return the concatenation of the filtered bounds.
    filteredLefts ::: filteredRights

  /** Merge two lists of bounds such that either of those must be satisfied. */
  def joinBounds(leftBranch: SubClauses, rightBranch: SubClauses): List[SubClause] =
    // The variables declared in a branch are local to it, and are eliminated before the join when
    // possible, since the join nests the remaining ones in the guards of the joined bounds, where
    // they can no longer be eliminated (see `eliminateLocalVars`).
    val leftClauses = ctx.eliminateLocalVars(leftBranch)
    val rightClauses = ctx.eliminateLocalVars(rightBranch)
    val leftTypeDecls = leftClauses.typeVarDecls
    val rightTypeDecls = rightClauses.typeVarDecls
    val fullCtx = ctx.extend(leftTypeDecls.asSubClauses, rightTypeDecls.asSubClauses)
    // Only the asserted bounds of the branches are joined, since their effective bounds may rely
    // on the assumptions of their branch (see `BoundKind`).
    val lefts = leftClauses.assertedBounds.combineVarBounds()
    val rights = rightClauses.assertedBounds.combineVarBounds()
    val outerVars = ctx.clauses.typeVarDecls.iterator.map(_.var_).toSet
    val rightTypes = rights.iterator.map(b => (b.var_, b.dir) -> b.type_).toMap
    // A guarded lower bound contains its body even when its guard is false. Dually, a guarded
    // upper bound is contained in its body. If both projections agree, the joined row therefore
    // entails the common bound, so the other rows can omit it from their guards. Keep the row
    // itself: if neither branch guard holds, it requires the variable to be extremal.
    val sharedRows = lefts.iterator.filter { b =>
      outerVars(b.var_) &&
        rightTypes.get((b.var_, b.dir)).exists(sameTypeSyntax(b.type_, _)) &&
        b.type_.getVars.subsetOf(outerVars)
    }.map(b => (b.var_, b.dir)).toSet
    val upperBounds = fullCtx.joinBoundsDir(lefts, rights, Direction.Sub, sharedRows)
    val lowerBounds = fullCtx.joinBoundsDir(lefts, rights, Direction.Super, sharedRows)
    upperBounds ::: lowerBounds ::: leftTypeDecls ::: rightTypeDecls

  /** Join combined branch projections in one direction, omitting guards entailed by the rows. */
  private[ctml] def joinBoundsDir(lefts: List[Bound], rights: List[Bound], dir: Direction,
      shared: Set[(TypeVar, Direction)] = Set.empty): List[Bound] =
    val leftGuards = lefts.filterNot(b => shared((b.var_, b.dir)))
    val rightGuards = rights.filterNot(b => shared((b.var_, b.dir)))
    getBoundedVarsDir(lefts, rights, dir).map: v =>
      val left = ctx.getBranchVarBound(v, lefts, leftGuards, dir)
      val right = ctx.getBranchVarBound(v, rights, rightGuards, dir)
      Bound(v, dir, ctx.joinVarBounds(left, right, dir), BoundKind.Asserted)

  /** Get the variables bounded in a given typing direction in either of two bound lists. */
  private def getBoundedVarsDir(lefts: List[Bound], rights: List[Bound], dir: Direction): List[TypeVar] =
    val typeVars = ctx.clauses.typeVarDecls.map(_.var_).toList
    val leftVars  = lefts.filterBoundedVars(typeVars, dir)
    val rightVars = rights.filterBoundedVars(typeVars, dir)
    leftVars.concatAllUnique(rightVars)

  /** Combine the two projections of a variable, each guarded by its branch obligations. */
  private def joinVarBounds(left: (Type, List[Constraint]), right: (Type, List[Constraint]),
      dir: Direction): Type =
    given SubContext = ctx
    val (leftBound, filteredLefts) = left
    val (rightBound, filteredRights) = right
    // The bound of each branch is guarded by the other constraints of the branch. When the guard of
    // a branch does not hold, its guarded bound should act as the identity of the joint that
    // combines the branch bounds, so that only the other branch remains. Upper bounds are thus
    // guarded by constraining types, which act as `⊥`, the identity of their union, and lower bounds
    // by constrained types, which act as `⊤`, the identity of their intersection (this corresponds
    // to the paper's dual context join).
    // Both choices are forced, since the other kind of guarded type acts as the absorbing element of
    // the joint, and so erases the bounds of the other branch:
    // - Guarding upper bounds by constrained types as well turns an upper bound
    //   `({Δl} ⟹ Int) ∨ ({Δr} ⟹ Str)` into `⊤` as soon as either guard does not hold. Notably, a
    //   branch that does not bound a variable from above contributes `{Δ} ⟹ ⊤`, which is `⊤`
    //   whatever `Δ`, so that the variable is not bounded from above at all (e.g. the parameter `b`
    //   of `baz` in `ctmlLet.mls`).
    // - Guarding lower bounds by constraining types as well lets them be eliminated without proving
    //   their guard, since they are encoded as negated constrained types: a lower bound
    //   `¬({Δl} ⟹ ¬Int) ∧ ¬({Δr} ⟹ ¬Str)` lets a variable be used as `Int` even when `Δl` does not
    //   hold.
    val (leftType, rightType) = dir match
      case Direction.Sub =>
        (
          makeConstrainingType(leftBound, filteredLefts),
          makeConstrainingType(rightBound, filteredRights),
        )
      case Direction.Super =>
        (
          makeConstrainedType(leftBound, filteredLefts),
          makeConstrainedType(rightBound, filteredRights),
        )

    hkmc2.ctml.core.combine.combine(!dir.jointMode, leftType, rightType)

  /** Get the bound of a variable in the bounds of a branch, and the constraints of the branch that
   *  guard it. */
  private def getBranchVarBound(var_ : TypeVar, bounds: List[Bound], guards: List[Bound],
      dir: Direction): (Type, List[Constraint]) =
    // A variable may have several bounds in the same direction in a branch, e.g. the bound of the
    // pattern of a match and the bound of a nested match, which must all be kept, both in the bound
    // of the variable and in the guards of the other variables.
    val bound = bounds.getVarDirType(var_, dir)
    val boundCtx = ctx.extend(Bound(var_, dir, bound, BoundKind.Asserted))
    // The guard is made of the other bounds of the branch, except those that hold given the bound of
    // the variable. The bound of the variable itself is removed syntactically, rather than by
    // checking that it holds, which may fail: e.g. a rigid variable is not compared to a
    // constraining type using its bound, since the constraining type is contraposed first, so that
    // the guard of a variable would otherwise contain its own bound.
    val guard = boundCtx
      .removeSatisfiedBounds(guards.filterNot(_.isTypeVarDirBound(var_, dir)))
      .sortBounds()(using boundCtx)
      .map(_.toConstraint)
    (bound, guard)
