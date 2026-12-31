module

public import SigmaModel.Proofs.Pin.LocalBounds.Closed.PinLocalBounds
public import SigmaModel.Proofs.Pin.Patch.Proof
public import SigmaModel.Proofs.Pin.VerticalBounds.Proof

/-! `PinVerticalBounds.Stmt`: the inputs of `PinVerticalBounds.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `PinVerticalBounds.Stmt` without open inputs. -/
theorem PinVerticalBounds.proof : PinVerticalBounds.Stmt :=
  PinVerticalBounds.proof_of
    SigmaModel.PinLocalBounds.proof
    SigmaModel.PinPatchTensor.proof

end SigmaModel
