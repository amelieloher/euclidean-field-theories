module

public import SigmaModel.Proofs.Tilt.Assembled.Closed.TiltFailRuns
public import SigmaModel.Proofs.Tilt.PathGain.Closed.TiltPathGain
public import SigmaModel.Proofs.Tilt.PathTerm.Proof
public import SigmaModel.Proofs.Tilt.Recorded.Proof

/-! `TiltPathTerm.Stmt`: the inputs of `TiltPathTerm.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `TiltPathTerm.Stmt` without open inputs. -/
theorem TiltPathTerm.proof : TiltPathTerm.Stmt :=
  TiltPathTerm.proof_of
    SigmaModel.TiltPathGain.proof
    SigmaModel.TiltFailRuns.proof
    SigmaModel.TiltRecordedReference.proof

end SigmaModel
