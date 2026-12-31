module

public import SigmaModel.Proofs.Cal.EntropyJoint.Closed.CalEntropyJoint
public import SigmaModel.Proofs.Cal.TiltProjection.Proof
public import SigmaModel.Proofs.Tilt.Assembled.Closed.TiltGrowth
public import SigmaModel.Proofs.Tilt.PathGain.Proof

/-! `TiltPathGain.Stmt`: the inputs of `TiltPathGain.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `TiltPathGain.Stmt` without open inputs. -/
theorem TiltPathGain.proof : TiltPathGain.Stmt :=
  TiltPathGain.proof_of
    SigmaModel.TiltGrowth.proof
    SigmaModel.CalEntropyJoint.proof
    SigmaModel.CalTiltProjection.proof

end SigmaModel
