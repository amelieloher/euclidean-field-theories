module

public import SigmaModel.Proofs.Count.Common.Closed.CountCommon
public import SigmaModel.Proofs.Count.RotationContinuity.Closed.CountRotationContinuity
public import SigmaModel.Proofs.Count.Terminal.Rotation

/-! `CountRotation.Stmt`: the inputs of `CountRotation.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `CountRotation.Stmt` without open inputs. -/
theorem CountRotation.proof : CountRotation.Stmt :=
  CountRotation.proof_of
    SigmaModel.CountCommon.proof
    SigmaModel.CountRotationContinuity.proof

end SigmaModel
