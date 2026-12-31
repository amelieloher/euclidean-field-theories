module

public import SigmaModel.Proofs.Cost.FactorTwo.FactorTwo
public import SigmaModel.Proofs.Cost.Higher.Closed.CostHigherMoment
public import SigmaModel.Proofs.Cost.TraceLow.Closed.CostTraceLowMoment
public import SigmaModel.Proofs.FormCalc.Cost.TraceRatio

/-! `CostTraceFactorTwo.Stmt`: the inputs of `CostTraceFactorTwo.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `CostTraceFactorTwo.Stmt` without open inputs. -/
theorem CostTraceFactorTwo.proof : CostTraceFactorTwo.Stmt :=
  CostTraceFactorTwo.proof_of
    SigmaModel.CostTraceLowMoment.proof
    SigmaModel.CostHigherMoment.proof
    SigmaModel.FormCalc.TraceRatioBounds.proof

end SigmaModel
