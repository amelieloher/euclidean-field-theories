module

public import SigmaModel.Proofs.JoinCont.DiskBounds.Bounds
public import SigmaModel.Proofs.JoinCont.LogCutoff.Proof
public import SigmaModel.Proofs.JoinCont.PolarCircle.Circle
public import SigmaModel.Proofs.JoinCont.Port.Three.RingParameters

/-! `JoinContRingParameters.Stmt`: the inputs of `JoinContRingParameters.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `JoinContRingParameters.Stmt` without open inputs. -/
theorem JoinContRingParameters.proof : JoinContRingParameters.Stmt :=
  JoinContRingParameters.proof_of
    SigmaModel.JoinContLogCutoff.proof
    SigmaModel.JoinContCircle.proof
    SigmaModel.JoinContAnnulusBound.proof

end SigmaModel
