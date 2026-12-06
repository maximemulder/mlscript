package hkmc2.ctml.core.inference

import hkmc2.ctml.core.context.*
import hkmc2.ctml.core.subtyping.SearchInconclusive
import hkmc2.ctml.core.structural.hasVar
import hkmc2.ctml.core.var_.*
import hkmc2.ctml.types.*

/** Try one recursive domain for a unary structural consumer. The synthetic fix reference
 *  identifies a translated recursive binding. Both candidate construction and checking charge
 *  the enclosing search session. A type error leaves ordinary inference available. */
private[inference] def inferChildContract(app: EApp)
    (using ctx: TypeContext): Option[(Type, SubClauses)] = app match
  case EApp(fix @ EVar(TermVar("fix", None)),
      step @ ELam(Some(LambdaParam(self, None)), ELam(Some(LambdaParam(input, None)), body))) =>
    try
      for
        arms <- matchArms(input, body)
        contract <- propose(arms, self)
      yield infer(EApp(ETypeApp(fix, List(contract)), EAscr(step, TLam(contract, contract))))
    catch
      case _: TypeError => None
      case e: SearchInconclusive if !e.global => None
  case _ => None

/** A closed sequence of tests on one variable. The original ordered match is used in validation. */
private def matchArms(input: TermVar, body: Expr): Option[List[ELam]] = body match
  case EApp(ELam(Some(LambdaParam(alias, None)), next), EVar(`input`))
      if alias == input || !next.freeVars(input) => matchArms(alias, next)
  case EMatch(EVar(`input`), pattern, yes, no) =>
    val one = ELam(Some(LambdaParam(input, None)), EMatch(EVar(input), pattern, yes, None))
    no.fold(Option(List.empty[ELam]))(matchArms(input, _)).map(one :: _)
  case _ => None

/** Use a base arm to seed the result. Run ordinary inference on every remaining arm with a
 *  rigid, opaque child type. The domains of the resulting arrows describe one input layer. */
private def propose(arms: List[ELam], self: TermVar)(using ctx: TypeContext): Option[Type] =
  val base = arms.find(arm => !arm.freeVars(self))
  base.flatMap: seed =>
    infer(seed) match
      case (seedType @ TLam(_, result: TClass), SubClauses(Nil)) =>
        val child = newFreshVar()
        val scoped = ctx.mapSub(_.declTypeVar(child, TypeVarKind.Rigid))
          .extendTerm(TermVarDecl(self, TLam(TVar(child), result)))
        val domains = arms.map: arm =>
          val answer = if arm eq seed then (seedType, SubClauses.empty) else infer(arm)(using scoped)
          answer match
            case (TLam(domain, `result`), SubClauses(Nil)) =>
              recordDomain(domain, child)
            case _ => None
        if domains.exists(_.isEmpty) then None
        else
          val layer = domains.flatten.reduceLeft((a, b) => TJointType(JointMode.Union, a, b))
          Option.when(layer.hasVar(child)):
            val x = TVar(child)
            TLam(TUniv(child, TConstrained(x, Constraint(x, Direction.Super, layer))), result)
      case _ => None

/** Place the tag first, then the fields by name. The subtype search cost depends on the
 *  association and order of equivalent intersections. */
private def recordDomain(t: Type, child: TypeVar): Option[Type] =
  val parts = t.jointOperands(JointMode.Inter)
  val tags = parts.collect { case tag: TClass => tag }
  val fields = parts.collect { case field: TField => field }.sortBy(_.name)
  val supported = fields.forall:
    case TField(_, TTop | _: TClass) => true
    case TField(_, TVar(v)) => v == child
    case _ => false
  Option.when(tags.size == 1 && parts.size == fields.size + 1 && supported):
    fields.foldLeft(tags.head: Type)((a, b) => TJointType(JointMode.Inter, a, b))
