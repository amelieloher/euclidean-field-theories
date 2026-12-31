module

public import SigmaModel.Proofs.Exp.FarResidual.Proof
public import SigmaModel.Proofs.Exp.LargeStep.Closed.LargeStep
public import SigmaModel.Proofs.Obs.Covariance.Prediction

/-! `FarResidual.Stmt`: the inputs of `FarResidual.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `FarResidual.Stmt` without open inputs. -/
theorem FarResidual.proof : FarResidual.Stmt :=
  FarResidual.proof_of
    SigmaModel.Prediction.proof
    SigmaModel.LargeStep.proof

end SigmaModel
