module

public import SigmaModel.Proofs.Obs.Initial.Density
public import SigmaModel.Proofs.Step.Induction.Closed.Restore
public import SigmaModel.Proofs.Step.Induction.Step

/-! `Step.Stmt`: the inputs of `Step.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `Step.Stmt` without open inputs. -/
theorem Step.proof : Step.Stmt :=
  Step.proof_of
    SigmaModel.Restore.proof
    SigmaModel.InitialDensity.proof

end SigmaModel
