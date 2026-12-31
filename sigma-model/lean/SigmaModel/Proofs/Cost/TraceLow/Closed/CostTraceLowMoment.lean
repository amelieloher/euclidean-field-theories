module

public import SigmaModel.Proofs.Cost.PathLength.Closed.CostPathLength
public import SigmaModel.Proofs.Cost.PathLength.Closed.CostPathLoss
public import SigmaModel.Proofs.Cost.TraceLow.Proof
public import SigmaModel.Proofs.Drift.SetupExists.Closed.RegularSetupExists

/-! `CostTraceLowMoment.Stmt`: the inputs of `CostTraceLowMoment.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `CostTraceLowMoment.Stmt` without open inputs. -/
theorem CostTraceLowMoment.proof : CostTraceLowMoment.Stmt :=
  CostTraceLowMoment.proof_of
    SigmaModel.RegularSetupExists.proof
    SigmaModel.CostPathLength.proof
    SigmaModel.CostPathLoss.proof

end SigmaModel
