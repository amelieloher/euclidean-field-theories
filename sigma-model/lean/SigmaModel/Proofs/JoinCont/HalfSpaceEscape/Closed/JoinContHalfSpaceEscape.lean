module

public import SigmaModel.Proofs.JoinCont.HalfSpaceEscape.Escape
public import SigmaModel.Proofs.JoinCont.Maximum.Proof
public import SigmaModel.Proofs.JoinCont.Poisson.Decay
public import SigmaModel.Proofs.JoinCont.Poisson.Test

/-! `JoinContHalfSpaceEscape.Stmt`: the inputs of `JoinContHalfSpaceEscape.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `JoinContHalfSpaceEscape.Stmt` without open inputs. -/
theorem JoinContHalfSpaceEscape.proof : JoinContHalfSpaceEscape.Stmt :=
  JoinContHalfSpaceEscape.proof_of
    SigmaModel.JoinContPoissonTest.proof
    SigmaModel.JoinContPoissonDecay.proof
    SigmaModel.JoinContHalfSpaceMaximum.proof

end SigmaModel
