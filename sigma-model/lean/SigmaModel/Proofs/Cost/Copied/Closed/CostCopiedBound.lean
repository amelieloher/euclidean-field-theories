module

public import SigmaModel.Proofs.Cost.Adjoint.Closed.CostCopiedAdjoint
public import SigmaModel.Proofs.Cost.Copied.Proof
public import SigmaModel.Proofs.Cost.LiftOne.Closed.CostLabelOneLift
public import SigmaModel.Proofs.Cost.LiftTwo.Closed.CostLabelTwoLift
public import SigmaModel.Proofs.Pin.Identity.Closed.PinPrimitiveIdentity
public import SigmaModel.Proofs.Pin.Inputs.Inputs
public import SigmaModel.Proofs.Pin.PrimitiveBounds.Proof

/-! `CostCopiedBound.Stmt`: the inputs of `CostCopiedBound.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `CostCopiedBound.Stmt` without open inputs. -/
theorem CostCopiedBound.proof : CostCopiedBound.Stmt :=
  CostCopiedBound.proof_of
    SigmaModel.PinPrimitiveInputs.proof
    SigmaModel.PinPrimitiveIdentity.proof
    SigmaModel.PinPrimitiveBounds.proof
    SigmaModel.CostCopiedAdjoint.proof
    SigmaModel.CostLabelOneLift.proof
    SigmaModel.CostLabelTwoLift.proof

end SigmaModel
