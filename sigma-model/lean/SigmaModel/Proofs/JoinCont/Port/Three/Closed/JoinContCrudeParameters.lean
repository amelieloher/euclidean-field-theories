module

public import SigmaModel.Proofs.JoinCont.DiskBounds.Bounds
public import SigmaModel.Proofs.JoinCont.LogCutoff.Proof
public import SigmaModel.Proofs.JoinCont.PolarCircle.Circle
public import SigmaModel.Proofs.JoinCont.Port.Three.CrudeParameters

/-! `JoinContCrudeParameters.Stmt`: the inputs of `JoinContCrudeParameters.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `JoinContCrudeParameters.Stmt` without open inputs. -/
theorem JoinContCrudeParameters.proof : JoinContCrudeParameters.Stmt :=
  JoinContCrudeParameters.proof_of
    SigmaModel.JoinContLogCutoff.proof
    SigmaModel.JoinContCircle.proof
    SigmaModel.JoinContAnnulusBound.proof

end SigmaModel
