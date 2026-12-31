module

public import SigmaModel.Proofs.Pin.Inputs.Inputs
public import SigmaModel.Proofs.Pin.PrimitiveBounds.Proof
public import SigmaModel.Proofs.Pin.Identity.Closed.PinPrimitiveIdentity

/-! The joint primitive (L4577–L4596, L4683–L4710) from its three inputs. -/

public section

namespace SigmaModel

theorem PinPrimitive.proof : PinPrimitive.Stmt :=
  pinPrimitive_of_inputs PinPrimitiveInputs.proof PinPrimitiveIdentity.proof
    PinPrimitiveBounds.proof

end SigmaModel

