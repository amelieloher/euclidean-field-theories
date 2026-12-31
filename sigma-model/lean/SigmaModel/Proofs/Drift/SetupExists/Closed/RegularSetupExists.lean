module

public import SigmaModel.Proofs.Drift.OrdinaryTower.Closed.OrdinaryTower
public import SigmaModel.Proofs.Drift.Rate.Closed.DriftRate
public import SigmaModel.Proofs.Drift.Rate.Closed.OrdinaryRun
public import SigmaModel.Proofs.Drift.SetupExists.Exists
public import SigmaModel.Proofs.Step.BoxComparison.Closed.FormalBox

/-! `RegularSetupExists.Stmt`: the inputs of `RegularSetupExists.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `RegularSetupExists.Stmt` without open inputs. -/
theorem RegularSetupExists.proof : RegularSetupExists.Stmt :=
  RegularSetupExists.proof_of
    SigmaModel.OrdinaryTower.proof
    SigmaModel.FormalBox.proof
    SigmaModel.DriftRate.proof
    SigmaModel.OrdinaryRun.proof

end SigmaModel
