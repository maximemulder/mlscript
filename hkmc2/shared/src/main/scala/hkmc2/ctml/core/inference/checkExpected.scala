package hkmc2.ctml.core.inference

import hkmc2.ctml.config.config
import hkmc2.ctml.core.context.*
import hkmc2.ctml.core.subtyping.checkSubtype
import hkmc2.ctml.core.simplification.positiveCarrierLayer
import hkmc2.ctml.types.*

/** Check a body against a supplied result, retaining all inferred obligations. */
private[inference] def checkExpected(expr: Expr, expected: Type)
    (using ctx: TypeContext): SubClauses =
  (expr, expected) match
    case (ELam(Some(LambdaParam(name, None)), body), TLam(domain, result)) =>
      checkBound(name, domain, body, result)
    case (EApp(ELam(Some(LambdaParam(name, None)), body), value), _) =>
      // An immutable let, including the bindings inserted around UCS scrutinees and projections.
      val (t, ins) = infer(value)
      ins.concat(checkBound(name, t, body, expected)(using ctx.extendSub(ins)))
    case _ =>
      val (t, ins) = infer(expr)
      typingSubtypeSeq(t, expected, ins)

/** Splitting is justified at the lambda binding the tested value. Check the same
 *  abstraction on each input and use arrow domain distribution to reassemble its type.
 *  An immutable let supplies just such an abstraction for a computed scrutinee. */
private def checkBound(name: TermVar, domain: Type, body: Expr, expected: Type)
    (using ctx: TypeContext): SubClauses =
  body match
    case m @ EMatch(EVar(`name`), _, _, _) if name.id.isDefined =>
      val layer = positiveCarrierLayer(domain)(using ctx.sub).getOrElse(domain)
      layer.jointOperands(JointMode.Union).foldLeft(SubClauses.empty): (ins, part) =>
        ins.concat(checkPart(m, name, part, expected)(using ctx.extendSub(ins)))
    case _ => checkExpected(body, expected)(using ctx.extendTerm(TermVarDecl(name, domain)))

/** Follow the actual ordered decision tree for one input alternative. Where neither side is
 *  proved unreachable, both residuals must check. A missing else requires a coverage proof. */
private def checkPart(expr: Expr, name: TermVar, part: Type, expected: Type)
    (using ctx: TypeContext): SubClauses =
  expr match
    case EMatch(EVar(`name`), pattern, yes, no) =>
      if !config.arbitraryPatterns && !pattern.isPattern then
        throw TypeError(Some(s"Pattern ${pattern} is not a supported runtime pattern."))
      no match
        case None =>
          val ins = typingSubtype(part, pattern)
          ins.concat(checkPart(yes, name, part, expected)(using ctx.extendSub(ins)))
        case Some(other) =>
          if checkSubtype(part, pattern)(using ctx.sub) then
            checkPart(yes, name, part, expected)
          else if checkSubtype(part, TNeg(pattern))(using ctx.sub) then
            checkPart(other, name, part, expected)
          else
            val positive = TJointType(JointMode.Inter, part, pattern)
            val negative = TJointType(JointMode.Inter, part, TNeg(pattern))
            val ins = checkPart(yes, name, positive, expected)
            ins.concat(checkPart(other, name, negative, expected)(using ctx.extendSub(ins)))
    case _ =>
      checkExpected(expr, expected)(using ctx.extendTerm(TermVarDecl(name, part)))
