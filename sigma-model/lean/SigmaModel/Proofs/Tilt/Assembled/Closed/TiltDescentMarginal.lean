module

public import SigmaModel.Proofs.Cal.TiltProjection.Proof
public import SigmaModel.Proofs.Tilt.Assembled.TiltDescentMarginal
public import SigmaModel.Proofs.Tilt.DescentRuns.Main
public import SigmaModel.Proofs.Tilt.Recorded.Proof

/-! `TiltDescentMarginal.Stmt`: the inputs of `TiltDescentMarginal.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `TiltDescentMarginal.Stmt` without open inputs. -/
theorem TiltDescentMarginal.proof : TiltDescentMarginal.Stmt :=
  TiltDescentMarginal.proof_of
    SigmaModel.TiltRecordedReference.proof
    SigmaModel.TiltDescentRuns.proof
    SigmaModel.CalTiltProjection.proof

end SigmaModel
