package hkmc2.ctml.core

import hkmc2.ctml.core.context.*
import hkmc2.ctml.core.type_.impls.substitute.*
import hkmc2.ctml.types.*

extension (class_ : ClassVar)
  /** Check whether this class is a sub-class of another class. A class is considered sub-class of
   *  itself. */
  def isSubClass(other: ClassVar)(using ctx: SubContext): Boolean =
    if class_ == other then
      return true

    ctx.getClassDef(class_).parent match
      case Some(parent) =>
        parent.isSubClass(other)
      case None =>
        false

extension (type_ : Type)
  /** Type arguments refine the instance type but do not change its runtime tag. */
  def classTag(using ctx: SubContext): Option[ClassVar] = type_ match
    case TClass(tag, _) => Some(tag)
    case ClassType(tag, arguments) if ctx.getClassDef(tag).parameters.size == arguments.size =>
      Some(tag)
    case _ => None

/** A bare nominal tag ranges over all its declared parameter instances. */
def nominalArguments(declaration: ClassDecl, arguments: List[Type]): List[Type] =
  if arguments.isEmpty then declaration.parameters.map(_ => TTop) else arguments

/** Instantiate the field guaranteed by the constructor for the given receiver type. */
def nominalField(tag: ClassVar, arguments: List[Type], name: String)
    (using ctx: SubContext): Option[Type] =
  val declaration = ctx.getClassDef(tag)
  declaration.fields.get(name).map: field =>
    declaration.parameters.zip(nominalArguments(declaration, arguments)).foldLeft(field):
      case (current, (param, value)) => current.substitute(param, value)
