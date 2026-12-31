module

public import SigmaModel.Proofs.Pin.Leading.Closed.PinTensorLeading
public import SigmaModel.Proofs.Pin.LocalBounds.Proof

/-! `PinLocalBounds.Stmt`: the inputs of `PinLocalBounds.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `PinLocalBounds.Stmt` without open inputs. -/
theorem PinLocalBounds.proof : PinLocalBounds.Stmt :=
  PinLocalBounds.proof_of
    SigmaModel.PinTensorLeading.proof

end SigmaModel
