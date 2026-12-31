module

public import SigmaModel.Proofs.Tilt.Assembled.Closed.TiltPathBound
public import SigmaModel.Proofs.Tilt.Assembled.TiltSpinRecovery

/-! `TiltSpinRecovery.Stmt`: the inputs of `TiltSpinRecovery.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `TiltSpinRecovery.Stmt` without open inputs. -/
theorem TiltSpinRecovery.proof : TiltSpinRecovery.Stmt :=
  TiltSpinRecovery.proof_of
    SigmaModel.TiltPathBound.proof

end SigmaModel
