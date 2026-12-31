module

public import SigmaModel.Proofs.Pin.GoodPatch.Proof
public import SigmaModel.Proofs.Pin.TensorResidual.Proof

/-! `PinGoodPatchResidual.Stmt`: the inputs of `PinGoodPatchResidual.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `PinGoodPatchResidual.Stmt` without open inputs. -/
theorem PinGoodPatchResidual.proof : PinGoodPatchResidual.Stmt :=
  PinGoodPatchResidual.proof_of
    SigmaModel.PinTensorResidual.proof

end SigmaModel
