package hkmc2.ctml.core.inference

import hkmc2.ctml.config.*
import hkmc2.ctml.core.clauses.*
import hkmc2.ctml.core.context.*
import hkmc2.ctml.core.subtyping.*
import hkmc2.ctml.core.type_.*
import hkmc2.ctml.core.simplification.*
import hkmc2.ctml.types.*

extension (ctx: SubContext)
  /** Solve and simplify the type and clauses generated in a level, then quantify the remaining
   *  variables and constraints. */
  def processLevel(level: Int, type_ : Type, levelOuts: SubClauses,
      returnsInferredLambda: Boolean = false): Type =
    // The clauses of the level are simplified and quantified with a single bound per variable and
    // direction, which summarizes its asserted and effective bounds. Effective bounds hold in the
    // scope of the level, since those computed under further assumptions have already been removed
    // when leaving the scope of these assumptions (see `BoundKind`).
    val outs = levelOuts.summarizeBounds()

    debug(s"LEVEL CLAUSES (${level}) ${type_} OUT ${outs}")

    val typeCtx = ctx.extend(outs)
    val (type1, typeOuts0) = type_.hoistCtx(returnsInferredLambda)(using typeCtx).unwrapCtx

    val typeOuts1 = solve(typeOuts0)(using typeCtx).summarizeBounds()

    debug(s"LEVEL UNWRAP ${type1} OUT ${typeOuts1}")

    // Variables extruded through an outer variable have an effective level below their declaration
    // level. Keep them quantified: eliminating them by polarity would lose that outer dependency.
    val levelCtx = ctx.extend(outs.concat(typeOuts1))
    val noInlineVars = NoInlineVars(
      levelCtx.getLevelVars(level)
        .filter(levelCtx.getTypeVarEffectiveLevel(_) < level)
        .toSet
    )

    val (type2, typeOuts2) = typeCtx.simplifyLevel(type1, level, typeOuts1)(using noInlineVars)

    debug(s"LEVEL SIMPLIFY TYPE ${type2} OUT ${typeOuts2}")

    val type3 = type2.wrapCtx(typeOuts2)

    debug(s"LEVEL WRAP TYPE ${type3}")

    val (type4, outs4) = ctx.simplifyLevel(type3, level, outs)(using noInlineVars)

    debug(s"LEVEL SIMPLIFY ${type4} OUT ${outs4}")

    if config.checkUnsolvableConstreds then
      checkUnsolvableConstreds(type4, outs4)(using ctx)

    val type5 = type4.packageLevel(outs4, level, noInlineVars)

    debug(s"LEVEL RESULT ${type5}")

    type5

extension (ctx: TypeContext)
  /** Evaluate a type inference function in a new subtyping level and solve that level. */
  def withInferLevel(returnsInferredLambda: Boolean)
      (f: TypeContext => (Type, SubClauses)): Type =
    ctx.sub.withLevel((subCtx) =>
      val level = subCtx.level
      val innerCtx = ctx.copy(sub = subCtx)
      val (type_, outs) = f(innerCtx)
      subCtx.processLevel(level, type_, outs, returnsInferredLambda)
    )

/** Check whether a type contains outer unsolvable constrained types. */
def checkUnsolvableConstreds(type_ : Type, outs: SubClauses)(using ctx: SubContext) =
  val (_, constraints) = type_.getConstrainedComponents
  var clauses = outs
  for constraint <- constraints do
    clauses = subtypeConstraintSeq(constraint, clauses)(using ctx)
