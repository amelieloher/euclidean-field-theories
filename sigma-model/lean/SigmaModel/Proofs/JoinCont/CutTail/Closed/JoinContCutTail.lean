module

public import SigmaModel.Proofs.JoinCont.CutTail.Proof
public import SigmaModel.Proofs.JoinCont.Reciprocal.Density
public import SigmaModel.Proofs.JoinCont.Reciprocal.InversePowerTail
public import SigmaModel.Proofs.JoinCont.TailDecay.Proof

/-! `JoinContCutTail.Stmt`: the inputs of `JoinContCutTail.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `JoinContCutTail.Stmt` without open inputs. -/
theorem JoinContCutTail.proof : JoinContCutTail.Stmt :=
  JoinContCutTail.proof_of
    SigmaModel.JoinContReciprocalDensity.proof
    SigmaModel.JoinContTailDecay.proof
    SigmaModel.JoinContInversePowerTail.proof

end SigmaModel
