module

public import SigmaModel.Proofs.Cost.FactorTwo.TraceRate
public import SigmaModel.Proofs.Cost.Higher.Closed.CostHigherMoment
public import SigmaModel.Proofs.Cost.TraceLow.Closed.CostTraceLowMoment
public import SigmaModel.Proofs.FormCalc.Cost.TraceRatio

/-! `CostTraceRate.Stmt`: the inputs of `CostTraceRate.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `CostTraceRate.Stmt` without open inputs. -/
theorem CostTraceRate.proof : CostTraceRate.Stmt :=
  CostTraceRate.proof_of
    SigmaModel.CostTraceLowMoment.proof
    SigmaModel.CostHigherMoment.proof
    SigmaModel.FormCalc.TraceRatioBounds.proof

end SigmaModel
