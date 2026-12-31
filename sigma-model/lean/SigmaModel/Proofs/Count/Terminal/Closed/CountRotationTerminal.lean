module

public import SigmaModel.Proofs.Count.Common.Closed.CountCommon
public import SigmaModel.Proofs.Count.RotationContinuity.Closed.CountRotationContinuity
public import SigmaModel.Proofs.Count.Terminal.Rotation

/-! `CountRotationTerminal.Stmt`: the inputs of `CountRotationTerminal.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `CountRotationTerminal.Stmt` without open inputs. -/
theorem CountRotationTerminal.proof : CountRotationTerminal.Stmt :=
  CountRotationTerminal.proof_of
    SigmaModel.CountCommon.proof
    SigmaModel.CountRotationContinuity.proof

end SigmaModel
