module

public import SigmaModel.Proofs.JoinCont.Port.One.Closed.JoinContRingOrRelease
public import SigmaModel.Proofs.JoinCont.Port.Two.ExteriorStages

/-! `JoinContExteriorStages.Stmt`: the inputs of `JoinContExteriorStages.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `JoinContExteriorStages.Stmt` without open inputs. -/
theorem JoinContExteriorStages.proof : JoinContExteriorStages.Stmt :=
  JoinContExteriorStages.proof_of
    SigmaModel.JoinContRingOrRelease.proof

end SigmaModel
