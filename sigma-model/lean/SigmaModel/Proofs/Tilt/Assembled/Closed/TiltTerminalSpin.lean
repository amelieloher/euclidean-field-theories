module

public import SigmaModel.Proofs.Cal.EntropyTransfer.Closed.CalEntropyChordTransfer
public import SigmaModel.Proofs.Cal.EntropyTransfer.Closed.CalEntropyTransfer
public import SigmaModel.Proofs.Cal.SamplingLaw.Proof
public import SigmaModel.Proofs.Tilt.Assembled.Closed.TiltSpinRecovery
public import SigmaModel.Proofs.Tilt.Assembled.TiltTerminalSpin
public import SigmaModel.Proofs.Tilt.Windows.Tower

/-! `TiltTerminalSpin.Stmt`: the inputs of `TiltTerminalSpin.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `TiltTerminalSpin.Stmt` without open inputs. -/
theorem TiltTerminalSpin.proof : TiltTerminalSpin.Stmt :=
  TiltTerminalSpin.proof_of
    SigmaModel.TiltSpinRecovery.proof
    SigmaModel.CalEntropyChordTransfer.proof
    SigmaModel.CalEntropyTransfer.proof
    SigmaModel.TiltWindowTower.proof
    SigmaModel.CalSamplingLaw.proof

end SigmaModel
