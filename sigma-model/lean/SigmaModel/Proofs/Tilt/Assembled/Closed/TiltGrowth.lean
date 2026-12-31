module

public import SigmaModel.Proofs.Cal.Support.Step
public import SigmaModel.Proofs.Tilt.Assembled.TiltGrowth
public import SigmaModel.Proofs.Tilt.Closed.TiltGrowthStep
public import SigmaModel.Proofs.Tilt.ReciprocalSum.Proof

/-! `TiltGrowth.Stmt`: the inputs of `TiltGrowth.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `TiltGrowth.Stmt` without open inputs. -/
theorem TiltGrowth.proof : TiltGrowth.Stmt :=
  TiltGrowth.proof_of
    SigmaModel.TiltGrowthStep.proof
    SigmaModel.TiltReciprocalSum.proof
    SigmaModel.CalReverseStepSupport.proof

end SigmaModel
