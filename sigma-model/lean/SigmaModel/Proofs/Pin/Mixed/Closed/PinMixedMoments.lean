module

public import SigmaModel.Proofs.Pin.LocalBounds.Closed.PinLocalBounds
public import SigmaModel.Proofs.Pin.Mixed.Proof
public import SigmaModel.Proofs.Pin.Patch.Proof

/-! `PinMixedMoments.Stmt`: the inputs of `PinMixedMoments.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `PinMixedMoments.Stmt` without open inputs. -/
theorem PinMixedMoments.proof : PinMixedMoments.Stmt :=
  PinMixedMoments.proof_of
    SigmaModel.PinLocalBounds.proof
    SigmaModel.PinPatchTensor.proof

end SigmaModel
