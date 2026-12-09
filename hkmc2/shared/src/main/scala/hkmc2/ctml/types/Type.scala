package hkmc2.ctml.types

import hkmc2.ctml.utils.*
import hkmc2.ctml.utils.given

/** A type. */
sealed trait Type:
  /** Get the string representation of the object. */
  override def toString: String =
    this.show

/** The bottom type. */
case object TBot extends Type

/** The top type. */
case object TTop extends Type

/** The negation type. */
case class TNeg(val body: Type) extends Type

/** A type variable type. */
case class TVar(val var_ : TypeVar) extends Type

/** A class type, with its closed family recorded when the tag comes from a runtime pattern. */
case class TClass(val var_ : ClassVar, observedFamily: Option[ClassVar] = None) extends Type

/** An immutable record field. A value must have the field, with a value of the given type. */
case class TField(name: String, value: Type) extends Type

/** A tuple type. */
case class TTuple(val left: Type, val right: Type) extends Type

/** A lambda type. */
case class TLam(val param: Type, val ret: Type) extends Type

/** A joint type. */
case class TJointType(val mode: JointMode, val left: Type, val right: Type) extends Type

/** A type application. */
case class TApp(val abs: Type, val arg: Type) extends Type

/** A nominal class reference followed by zero or more type arguments. */
object ClassType:
  /** Use the same representation as other covariant type applications. */
  def apply(tag: ClassVar, arguments: List[Type]): Type =
    arguments.foldLeft(TClass(tag): Type)(TApp.apply)

  /** Recover the tag and its arguments in source order. */
  def unapply(type_ : Type): Option[(ClassVar, List[Type])] =
    @scala.annotation.tailrec
    def collect(head: Type, arguments: List[Type]): Option[(ClassVar, List[Type])] = head match
      case TClass(tag, _) => Some((tag, arguments))
      case TApp(abs, arg) => collect(abs, arg :: arguments)
      case _ => None
    collect(type_, Nil)

/** A universal quantification type. */
case class TUniv(val var_ : TypeVar, val body: Type) extends Type

/** A constrained type. */
case class TConstrained(val body: Type, val constraint: Constraint) extends Type

/** The top type type alias. */
type TBot = TBot.type

/** The bottom type type alias. */
type TTop = TTop.type

extension (type_ : Type)
  /** Get the components of a type. */
  def components: List[Type] =
    type_ match
      case TBot | TTop | TVar(_) | _: TClass =>
        Nil
      case TNeg(body) =>
        List(body)
      case TField(_, value) =>
        List(value)
      case TTuple(left, right) =>
        List(left, right)
      case TLam(param, ret) =>
        List(param, ret)
      case TJointType(_, left, right) =>
        List(left, right)
      case TApp(abs, arg) =>
        List(abs, arg)
      case TUniv(_, body) =>
        List(body)
      case TConstrained(body, constraint) =>
        List(constraint.left, constraint.right, body)

/** Implementation of the `Tree` trait for `Type`. */
given Tree[Type] with
  override def children(type_ : Type): List[Type] =
    type_.components

/** Implementation of the `Show` trait for `Type`. */
given Show[Type] with
  override def show(type_ : Type): String =
    showType(type_)

/** Convert the type to its string representation. */
private def showType(type_ : Type, parentOpen: Boolean = false): String =
  val (string, selfOpen) = type_ match
    case _: TBot =>
      ("⊥", false)
    case _: TTop =>
      ("⊤", false)
    case TNeg(body) =>
      (s"¬${showType(body, true)}", false)
    case TVar(var_) =>
      (var_.show, false)
    case TClass(var_, family) =>
      (if family.isDefined then s"match ${var_.show}" else var_.show, family.isDefined)
    case TField(name, value) =>
      (s"{${name}: ${showType(value)}}", false)
    case TTuple(left, right) =>
      (s"⟨${showType(left)}, ${showType(right)}⟩", false)
    case lambda: TLam =>
      (lambda.getLambdaComponents.map(showType(_, true)).mkString(" → "), true)
    case joint: TJointType =>
      (joint.getJointComponents.map(showType(_, true)).mkString(s" ${joint.mode.symbol} "), true)
    case TApp(abs, arg) =>
      (s"${showType(abs)}[${showType(arg)}]", false)
    case univ: TUniv =>
      val (vars, body) = getUnivComponents(univ)
      (s"∀${showTypeVars(vars)}. ${showType(body)}", true)
    case constrained: TConstrained =>
      val (body, bounds) = constrained.getConstrainedComponents
      (s"{${bounds.map(_.show).mkString(", ")}} ⟹ ${showType(body)}", true)

  // If the type is surrounded by spaces in its parent, and has spaces itself, add parentheses
  // around it.
  if parentOpen && selfOpen then
    s"(${string})"
  else
    string

/** Convert a list of type variables to its string representation. */
private def showTypeVars(vars: List[TypeVar]): String =
  vars.map(_.name).mkString(", ")

/** Convert a list of bounds to its string representation. */
private def showBounds(bounds: List[Bound]): String =
  bounds.reverse.map(_.show).mkString(", ")

extension (type_ : Type)
  /** Check whether the type is a binder type, that is, a universal or constrained type, whose body
   *  is under a quantified type variable or an assumed constraint. */
  def isBinder: Boolean =
    type_ match
      case TUniv(_, _) | TConstrained(_, _) =>
        true
      case _ =>
        false

  /** Get the right-recursive nested lambda components of the type. */
  def getLambdaComponents: List[Type] =
    type_ match
      case TLam(param, ret) =>
        param :: ret.getLambdaComponents
      case _ =>
        type_ :: Nil

  /** Get the right-recursive nested union type operands of the type. */
  def getUnionComponents: List[Type] =
    type_.getJointComponents(JointMode.Union)

  /** Get the right-recursive nested intersection type operands of the type. */
  def getInterComponents: List[Type] =
    type_.getJointComponents(JointMode.Inter)

  /** Get the right-recursive nested joint type operands of the type. */
  def getJointComponents: List[Type] =
    type_ match
      case TJointType(mode, left, right) =>
        left :: right.getJointComponents(mode)
      case _ =>
        type_ :: Nil

  /** Flatten both sides of a joint, keeping every other constructor opaque. */
  def jointOperands(mode: JointMode): List[Type] =
    /** Emit leaves in their written order even for a deeply left-associated joint. */
    @scala.annotation.tailrec
    def collect(pending: List[Type], found: List[Type]): List[Type] = pending match
      case TJointType(`mode`, left, right) :: tail => collect(left :: right :: tail, found)
      case operand :: tail => collect(tail, operand :: found)
      case Nil => found.reverse
    collect(List(type_), Nil)

  /** Get the right-recursive nested joint type operands of the same mode. */
  def getJointComponents(mode: JointMode): List[Type] =
    type_ match
      case TJointType(typeMode, left, right) if typeMode == mode =>
        left :: right.getJointComponents(mode)
      case _ =>
        type_ :: Nil

  /** Get the nested universal type variables of the type. */
  def getUnivComponents: (List[TypeVar], Type) =
    type_ match
      case TUniv(var_, body) =>
        val (nestedVars, nestedBody) = body.getUnivComponents
        (var_ :: nestedVars, nestedBody)
      case _ =>
        (Nil, type_)

  /** Get the nested constrained type constraints of the type. */
  def getConstrainedComponents: (Type, List[Constraint]) =
    type_ match
      case TConstrained(body, constraint) =>
        val (nestedBody, nestedConstraints) = body.getConstrainedComponents
        (nestedBody, constraint :: nestedConstraints)
      case _ =>
        (type_, Nil)
