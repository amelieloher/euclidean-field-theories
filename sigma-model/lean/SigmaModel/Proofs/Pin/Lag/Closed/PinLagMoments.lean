module

public import SigmaModel.Proofs.Pin.Comparison.Closed.PinComparison
public import SigmaModel.Proofs.Pin.Lag.Proof
public import SigmaModel.Proofs.Pin.Patch.Proof

/-! `PinLagMoments.Stmt`: the inputs of `PinLagMoments.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `PinLagMoments.Stmt` without open inputs. -/
theorem PinLagMoments.proof : PinLagMoments.Stmt :=
  PinLagMoments.proof_of
    SigmaModel.PinComparison.proof
    SigmaModel.PinPatchTensor.proof

end SigmaModel
