package hkmc2.ctml.types

import hkmc2.ctml.utils.*
import hkmc2.ctml.utils.given

/** A subtyping constraint. */
case class Constraint(val left: Type, val dir: Direction, val right: Type):
  /** The bound imposed on a variable in the requested direction, in either orientation. */
  def boundOf(variable: TypeVar, direction: Direction): Option[Type] = (left, right) match
    case (TVar(`variable`), endpoint) if dir == direction => Some(endpoint)
    case (endpoint, TVar(`variable`)) if dir != direction => Some(endpoint)
    case _ => None

  /** Polarity of the written left operand in a guarded type. In `{L ≤ U} ⟹ B`, enlarging L
   *  strengthens the guard and widens the type, so L has the polarity of the enclosing type. */
  def guardLeftPol(pol: Polarity): Polarity = pol * dir.rightPol

  /** Polarity of the written right operand, opposite to that of the written left operand. */
  def guardRightPol(pol: Polarity): Polarity = pol * dir.leftPol

  override def toString: String =
    this.show

/** Implementation of the `Show` trait for `Constraint`. */
given Show[Constraint] with
  override def show(constraint: Constraint): String =
    s"${constraint.left} ${constraint.dir} ${constraint.right}"
