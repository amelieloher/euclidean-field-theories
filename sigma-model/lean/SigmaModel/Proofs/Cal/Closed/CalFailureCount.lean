module

public import SigmaModel.Proofs.Cal.FailureCount
public import SigmaModel.Proofs.Cal.TraceCover.Proof
public import SigmaModel.Proofs.Cal.TraceMass.Proof
public import SigmaModel.Proofs.Hist.Reconstruction.RestrictedTheorem

/-! `CalFailureCount.Stmt`: the inputs of `CalFailureCount.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `CalFailureCount.Stmt` without open inputs. -/
theorem CalFailureCount.proof : CalFailureCount.Stmt :=
  CalFailureCount.proof_of
    SigmaModel.HistoryRestrictedRun.proof
    SigmaModel.CalTraceMass.proof
    SigmaModel.CalTraceCover.proof

end SigmaModel
