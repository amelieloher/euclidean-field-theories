module

public import SigmaModel.Proofs.JoinCont.HalfSpaceEscape.Closed.JoinContHalfSpaceEscape
public import SigmaModel.Proofs.JoinCont.InteriorEscape.Proof
public import SigmaModel.Proofs.JoinCont.MobiusEnergy.Proof
public import SigmaModel.Proofs.JoinCont.Sard.Proof

/-! `JoinContInteriorEscape.Stmt`: the inputs of `JoinContInteriorEscape.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `JoinContInteriorEscape.Stmt` without open inputs. -/
theorem JoinContInteriorEscape.proof : JoinContInteriorEscape.Stmt :=
  JoinContInteriorEscape.proof_of
    SigmaModel.JoinContSard.proof
    SigmaModel.JoinContMobiusEnergy.proof
    SigmaModel.JoinContHalfSpaceEscape.proof

end SigmaModel
