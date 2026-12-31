module

public import SigmaModel.Proofs.Obs.Covariance.Prediction
public import SigmaModel.Proofs.Obs.Isometry.Isometry
public import SigmaModel.Proofs.Spin.Contraction.Contraction

/-! `SpinCentredContraction.Stmt`: the inputs of `SpinCentredContraction.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `SpinCentredContraction.Stmt` without open inputs. -/
theorem SpinCentredContraction.proof : SpinCentredContraction.Stmt :=
  SpinCentredContraction.proof_of
    SigmaModel.Prediction.proof
    SigmaModel.Isometry.proof

end SigmaModel
