package hkmc2.ctml.core.inference

import hkmc2.ctml.core.context.*
import hkmc2.ctml.types.*

extension (type_ : Type)
  /** Check whether this type is an acceptable pattern or not. */
  def isPattern(using ctx: TypeContext): Boolean =
    type_ match
      case TTop | TBot =>
        true
      case TField(_, value) =>
        value.isPattern
      case TTuple(left, right) =>
        left.isPattern && right.isPattern
      case _: TClass =>
        true
      case TNeg(body) =>
        body.isPattern
      case TJointType(_, left, right) =>
        left.isPattern && right.isPattern
      case _ =>
        false

  /** Preserve closed-family tests as evidence in the bounds generated for a match. */
  def observePattern(using ctx: SubContext): Type = type_ match
    case tag: TClass =>
      ctx.getClassDef(tag.var_).parent match
        case Some(family) if ctx.getClassDef(family).variants.contains(tag.var_) =>
          tag.copy(observedFamily = Some(family))
        case _ => tag
    case TNeg(body) => TNeg(body.observePattern)
    case TJointType(mode, left, right) =>
      TJointType(mode, left.observePattern, right.observePattern)
    case TField(name, value) => TField(name, value.observePattern)
    case TTuple(left, right) => TTuple(left.observePattern, right.observePattern)
    case _ => type_
