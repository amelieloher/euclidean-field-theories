module

public import SigmaModel.Proofs.Cal.Trace.Closed.CalTrace
public import SigmaModel.Proofs.Tilt.Positive.Closed.TiltPositive
public import SigmaModel.Proofs.Tilt.SeparatedTrace.Proof

/-! `TiltSeparatedTrace.Stmt`: the inputs of `TiltSeparatedTrace.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `TiltSeparatedTrace.Stmt` without open inputs. -/
theorem TiltSeparatedTrace.proof : TiltSeparatedTrace.Stmt :=
  TiltSeparatedTrace.proof_of
    SigmaModel.TiltPositive.proof
    SigmaModel.CalTrace.proof

end SigmaModel
