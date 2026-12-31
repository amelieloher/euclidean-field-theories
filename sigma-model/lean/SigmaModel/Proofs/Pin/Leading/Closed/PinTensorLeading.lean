module

public import SigmaModel.Proofs.Pin.Leading.Proof
public import SigmaModel.Proofs.Pin.Source.Affine

/-! `PinTensorLeading.Stmt`: the inputs of `PinTensorLeading.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `PinTensorLeading.Stmt` without open inputs. -/
theorem PinTensorLeading.proof : PinTensorLeading.Stmt :=
  PinTensorLeading.proof_of
    SigmaModel.PinSourceAffine.proof

end SigmaModel
