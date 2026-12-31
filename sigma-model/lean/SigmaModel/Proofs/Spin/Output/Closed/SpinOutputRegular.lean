module

public import SigmaModel.Proofs.Obs.Covariance.Covariance
public import SigmaModel.Proofs.Obs.Isometry.Isometry
public import SigmaModel.Proofs.Spin.Output.Proof

/-! `SpinOutputRegular.Stmt`: the inputs of `SpinOutputRegular.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `SpinOutputRegular.Stmt` without open inputs. -/
theorem SpinOutputRegular.proof : SpinOutputRegular.Stmt :=
  SpinOutputRegular.proof_of
    SigmaModel.Isometry.proof
    SigmaModel.Covariance.proof

end SigmaModel
