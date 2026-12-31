module

public import SigmaModel.Proofs.Exp.Exponent.Smooth
public import SigmaModel.Proofs.Exp.KineticExponent.Closed.KineticExponentIdentity

/-! `ExponentIdentity.Stmt`: the inputs of `ExponentIdentity.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `ExponentIdentity.Stmt` without open inputs. -/
theorem ExponentIdentity.proof : ExponentIdentity.Stmt :=
  ExponentIdentity.proof_of
    SigmaModel.KineticExponentIdentity.proof

end SigmaModel
