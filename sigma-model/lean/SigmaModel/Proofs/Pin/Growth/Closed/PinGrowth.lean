module

public import SigmaModel.Proofs.Pin.Comparison.Closed.PinComparison
public import SigmaModel.Proofs.Pin.Growth.Proof
public import SigmaModel.Proofs.Pin.Lag.Closed.PinLagMoments
public import SigmaModel.Proofs.Pin.Mixed.Closed.PinMixedMoments
public import SigmaModel.Proofs.Pin.VerticalBounds.Closed.PinVerticalBounds

/-! `PinGrowth.Stmt`: the inputs of `PinGrowth.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `PinGrowth.Stmt` without open inputs. -/
theorem PinGrowth.proof : PinGrowth.Stmt :=
  PinGrowth.proof_of
    SigmaModel.PinMixedMoments.proof
    SigmaModel.PinLagMoments.proof
    SigmaModel.PinComparison.proof
    SigmaModel.PinVerticalBounds.proof

end SigmaModel
