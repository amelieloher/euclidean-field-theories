module

public import SigmaModel.Proofs.Cal.Assembled.Closed.CalCancelSmoothing
public import SigmaModel.Proofs.Cal.CancelAnalytic.Proof
public import SigmaModel.Proofs.Cal.CancelContraction.Proof
public import SigmaModel.Proofs.Cal.CancelRemainder.Proof

/-! `CalCancelAnalytic.Stmt`: the inputs of `CalCancelAnalytic.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `CalCancelAnalytic.Stmt` without open inputs. -/
theorem CalCancelAnalytic.proof : CalCancelAnalytic.Stmt :=
  CalCancelAnalytic.proof_of
    SigmaModel.CalCancelSmoothing.proof
    SigmaModel.CalCancelContraction.proof
    SigmaModel.CalCancelRemainder.proof

end SigmaModel
