module

public import SigmaModel.Proofs.Tilt.Assembled.Closed.TiltWordCoupling
public import SigmaModel.Proofs.Tilt.Assembled.TiltReplay
public import SigmaModel.Proofs.Tilt.Chord.Proof
public import SigmaModel.Proofs.Tilt.NoiseCoupling.Proof

/-! `TiltReplay.Stmt`: the inputs of `TiltReplay.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `TiltReplay.Stmt` without open inputs. -/
theorem TiltReplay.proof : TiltReplay.Stmt :=
  TiltReplay.proof_of
    SigmaModel.TiltNoiseCoupling.proof
    SigmaModel.TiltWordCoupling.proof
    SigmaModel.TiltChord.proof

end SigmaModel
