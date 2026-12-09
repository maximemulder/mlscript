package hkmc2.ctml.core.context

import hkmc2.ctml.config.*
import hkmc2.ctml.core.clauses.*
import hkmc2.ctml.core.combine.*
import hkmc2.ctml.core.var_.*
import hkmc2.ctml.core.structural.*
import hkmc2.ctml.core.type_.impls.*
import hkmc2.ctml.types.*

extension (ctx: TypeContext)
  /** Get the type of a term variable.
   *
   *  The elaborator resolves every variable, so a variable that is not in the context is one whose
   *  definition failed to type or is not supported, which is a type error of the term that uses
   *  it. Synthetic references select the oldest matching declaration, supplied by the prelude,
   *  so local bindings cannot capture compiler-generated literal and operator references. */
  def getVarType(variable: TermVar): Type =
    val declaration = if variable.id.isDefined then
      ctx.terms.find(_.variable == variable)
    else ctx.terms.findLast(_.variable.name == variable.name)
    declaration match
      case Some(var_) =>
        var_.type_
      case None =>
        throw TypeError(Some(s"Variable '${variable.name}' has no type."))

extension (ctx: SubContext)
  /** Get the class definition of a class variable. */
  def getClassDef(var_ : ClassVar): ClassDecl =
    ctx.clauses.iterator.classDefs.find(_.name == var_.name) match
      case Some(decl) =>
        decl
      case None =>
        throw new Exception(s"Class '${var_}' not found in the context.")

  /** Get the declaration of a type variable in the context. */
  def getTypeVarDecl(var_ : TypeVar): TypeVarDecl =
    ctx.clauses.iterator.typeVars.find(_.var_ == var_) match
      case Some(decl) =>
        decl
      case None =>
        throw new Exception(s"Type variable '${var_}' not found in the context.")

  /** Get all the asserted bounds of a type variable in a given typing direction. */
  def getAllVarBounds(var_ : TypeVar, dir: Direction): List[Type] =
    ctx.trail.search.flatMap(_.activeReads).foreach(_.readBound(var_, dir, asserted = true))
    ctx
      .clauses
      .varAssertedBounds(var_)
      .filter(_.dir == dir)
      .map(_.type_)
      .toList

  /** Get all the lower bounds of a type variable. */
  def getAllVarLowerBounds(var_ : TypeVar): List[Type] =
    ctx.getAllVarBounds(var_, Direction.Super)

  /** Get all the upper bounds of a type variable. */
  def getAllVarUpperBounds(var_ : TypeVar): List[Type] =
    ctx.getAllVarBounds(var_, Direction.Sub)

  /** Get the bound of a type variable in a given typing direction. */
  def getVarBound(var_ : TypeVar, dir: Direction): Type =
    ctx.varBound(var_, dir) match
      case Some(type_) =>
        type_
      case None =>
        getExtremalType(dir)

extension (type_ : Type)(using ctx: SubContext)
  /** Check whether the type is a flexible type variable. */
  def isFlexVar: Boolean =
    type_ match
      case TVar(var_) =>
        var_.isFlex
      case _ =>
        false

  /** Check whether the type is a rigid type variable. */
  def isRigidVar: Boolean =
    type_ match
      case TVar(var_) =>
        var_.isRigid
      case _ =>
        false

extension (var_ : TypeVar)(using ctx: SubContext)
  /** Get the declaration of a type variable in the context. */
  def decl: TypeVarDecl =
    ctx.getTypeVarDecl(var_)

  /** Get the kind of the type variable in the context. */
  def kind: TypeVarKind =
    var_.decl.kind

  /** Check whether the type variable is a flexible type variable. */
  def isFlex: Boolean =
    var_.kind == TypeVarKind.Flex

  /** Check whether the type variable is a rigid type variable. */
  def isRigid: Boolean =
    var_.kind == TypeVarKind.Rigid

  /** Get the level of the type variable in the context. */
  def level: Int =
    var_.decl.level

  /** Whether both effective bounds denote the same type by their syntax. */
  def hasEqualBounds: Boolean = sameTypeSyntax(var_.lowerBound, var_.upperBound)

  /** Get the bound of a type variable in a given direction. */
  def bound(dir: Direction) =
    ctx.getVarBound(var_, dir)

  /** Get the lower bound of the type variable. */
  def lowerBound: Type =
    var_.bound(using ctx)(Direction.Super)

  /** Get the upper bound of the type variable. */
  def upperBound: Type =
    var_.bound(using ctx)(Direction.Sub)

extension (type_ : Type)(using ctx: SubContext)
  /** Get the lowest polymorphic level of the type variables referenced in this type, if any. */
  def lowLevel: Option[Int] =
    type_.getVars
      .map(_.level)
      .minOption

  /** Get the highest polymorphic level of the type variables referenced in this type, if any. */
  def highLevel: Option[Int] =
    type_.getVars
      .map(_.level)
      .maxOption

extension (bound: Bound)(using ctx: SubContext)
  /** Get the lowest polymorphic level of the type variables referenced in this bound. */
  def lowLevel: Int =
    Iterator.single(bound.var_.level)
      .concat(bound.type_.lowLevel)
      .min

  /** Get the highest polymorphic level of the type variables referenced in this bound. */
  def highLevel: Int =
    Iterator.single(bound.var_.level)
      .concat(bound.type_.highLevel)
      .max
