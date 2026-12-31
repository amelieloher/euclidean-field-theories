module

public import SigmaModel.Proofs.Cal.Assembled.Closed.CalScalarControlled
public import SigmaModel.Proofs.Cal.Cancel.Closed.CalCancel
public import SigmaModel.Proofs.Cal.ScalarMoments.Closed.CalScalarMoments
public import SigmaModel.Proofs.Cal.Trace.Proof

/-! `CalTrace.Stmt`: the inputs of `CalTrace.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `CalTrace.Stmt` without open inputs. -/
theorem CalTrace.proof : CalTrace.Stmt :=
  CalTrace.proof_of
    SigmaModel.CalScalarMoments.proof
    SigmaModel.CalScalarControlled.proof
    SigmaModel.CalCancel.proof

end SigmaModel
