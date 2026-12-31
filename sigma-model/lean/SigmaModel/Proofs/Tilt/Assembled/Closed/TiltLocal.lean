module

public import SigmaModel.Proofs.Tilt.Assembled.Closed.TiltTerminalSpin
public import SigmaModel.Proofs.Tilt.Assembled.TiltLocal
public import SigmaModel.Proofs.Tilt.Restore.Proof

/-! `TiltLocal.Stmt`: the inputs of `TiltLocal.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `TiltLocal.Stmt` without open inputs. -/
theorem TiltLocal.proof : TiltLocal.Stmt :=
  TiltLocal.proof_of
    SigmaModel.TiltTerminalSpin.proof
    SigmaModel.TiltTerminalRestore.proof

end SigmaModel
