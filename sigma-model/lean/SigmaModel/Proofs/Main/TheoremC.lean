module

public import SigmaModel.Statements.Cost.Assembly

/-! t.cost: Theorem C from the named statements, through the checked assembly `costAssembly`. -/

public section

namespace SigmaModel

/-- Theorem C (t.cost), with inputs that are proved elsewhere. -/
theorem TheoremC.proof_of
    (htrace : CostTraceRate.Stmt)
    (hweak : MobCostWeakPeriod.Stmt) :
    TheoremC.Stmt :=
  costAssembly htrace hweak

end SigmaModel
