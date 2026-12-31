module

public import SigmaModel.Proofs.Exp.KineticExponent.Proof
public import SigmaModel.Proofs.Exp.LargeStep.Closed.LargeStep

/-! `KineticExponentIdentity.Stmt`: the inputs of `KineticExponentIdentity.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `KineticExponentIdentity.Stmt` without open inputs. -/
theorem KineticExponentIdentity.proof : KineticExponentIdentity.Stmt :=
  KineticExponentIdentity.proof_of
    SigmaModel.LargeStep.proof

end SigmaModel
