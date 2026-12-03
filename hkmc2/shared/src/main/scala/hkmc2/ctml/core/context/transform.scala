package hkmc2.ctml.core.context

import hkmc2.ctml.types.*

extension (ctx: SubContext)
  /** Rigidify the subtyping context by replacing all flexible type variables with rigid type
   *  variables. */
  def rigidify(): SubContext =
    val rigid = ctx.clauses.mapConserve:
      case TypeVarDecl(var_, TypeVarKind.Flex, original, level) =>
        TypeVarDecl(var_, TypeVarKind.Rigid, original, level)
      case clause => clause
    if rigid eq ctx.clauses then ctx else ctx.copy(clauses = rigid)
