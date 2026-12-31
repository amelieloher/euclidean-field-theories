module

public import SigmaModel.Proofs.Cal.Cancel.Proof
public import SigmaModel.Proofs.Cal.CancelAnalytic.Closed.CalCancelAnalytic

/-! `CalCancel.Stmt`: the inputs of `CalCancel.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `CalCancel.Stmt` without open inputs. -/
theorem CalCancel.proof : CalCancel.Stmt :=
  CalCancel.proof_of
    SigmaModel.CalCancelAnalytic.proof

end SigmaModel
