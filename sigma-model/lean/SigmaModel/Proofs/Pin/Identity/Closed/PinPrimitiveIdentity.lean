module

public import SigmaModel.Proofs.Pin.HistoryPrimitive.Proof
public import SigmaModel.Proofs.Pin.Identity.Identity

/-! `PinPrimitiveIdentity.Stmt`: the inputs of `PinPrimitiveIdentity.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `PinPrimitiveIdentity.Stmt` without open inputs. -/
theorem PinPrimitiveIdentity.proof : PinPrimitiveIdentity.Stmt :=
  PinPrimitiveIdentity.proof_of
    SigmaModel.PinHistoryPrimitive.proof

end SigmaModel
