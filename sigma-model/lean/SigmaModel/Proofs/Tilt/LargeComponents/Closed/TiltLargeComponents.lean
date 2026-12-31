module

public import SigmaModel.Proofs.Tilt.Assembled.Closed.TiltFailRuns
public import SigmaModel.Proofs.Tilt.DescentRuns.Main
public import SigmaModel.Proofs.Tilt.ExceptionalCount.Proof
public import SigmaModel.Proofs.Tilt.LargeComponents.Proof
public import SigmaModel.Proofs.Tilt.Recorded.Proof

/-! `TiltLargeComponents.Stmt`: the inputs of `TiltLargeComponents.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `TiltLargeComponents.Stmt` without open inputs. -/
theorem TiltLargeComponents.proof : TiltLargeComponents.Stmt :=
  TiltLargeComponents.proof_of
    SigmaModel.TiltRecordedReference.proof
    SigmaModel.TiltDescentRuns.proof
    SigmaModel.TiltFailRuns.proof
    SigmaModel.TiltExceptionalCount.proof

end SigmaModel
