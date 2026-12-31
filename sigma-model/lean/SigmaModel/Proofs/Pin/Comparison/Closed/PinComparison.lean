module

public import SigmaModel.Proofs.Pin.Comparison.Proof
public import SigmaModel.Proofs.Pin.Mixed.Closed.PinMixedMoments
public import SigmaModel.Proofs.Pin.VerticalBounds.Closed.PinVerticalBounds

/-! `PinComparison.Stmt`: the inputs of `PinComparison.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `PinComparison.Stmt` without open inputs. -/
theorem PinComparison.proof : PinComparison.Stmt :=
  PinComparison.proof_of
    SigmaModel.PinMixedMoments.proof
    SigmaModel.PinVerticalBounds.proof

end SigmaModel
