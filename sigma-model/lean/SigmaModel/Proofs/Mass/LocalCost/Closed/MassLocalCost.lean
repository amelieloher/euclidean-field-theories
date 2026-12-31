module

public import SigmaModel.Proofs.Cost.FactorTwo.Closed.CostTraceRate
public import SigmaModel.Proofs.Mass.LocalCost.Proof

/-! `MassLocalCost.Stmt`: the inputs of `MassLocalCost.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `MassLocalCost.Stmt` without open inputs. -/
theorem MassLocalCost.proof : MassLocalCost.Stmt :=
  MassLocalCost.proof_of
    SigmaModel.CostTraceRate.proof

end SigmaModel
