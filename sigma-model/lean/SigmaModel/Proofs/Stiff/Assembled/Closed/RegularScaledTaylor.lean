module

public import SigmaModel.Proofs.Stiff.Assembled.RegularScaledTaylor
public import SigmaModel.Proofs.Stiff.PolePolynomials.Closed.PolePolynomials
public import SigmaModel.Proofs.Stiff.PoleStiffness.Proof
public import SigmaModel.Proofs.Stiff.ScaledLaw.Proof
public import SigmaModel.Proofs.Stiff.ScaledRemainder.Closed.ScaledRemainder

/-! `RegularScaledTaylor.Stmt`: the inputs of `RegularScaledTaylor.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `RegularScaledTaylor.Stmt` without open inputs. -/
theorem RegularScaledTaylor.proof : RegularScaledTaylor.Stmt :=
  RegularScaledTaylor.proof_of
    SigmaModel.PolePolynomials.proof
    SigmaModel.PoleStiffness.proof
    SigmaModel.ScaledLaw.proof
    SigmaModel.ScaledRemainder.proof

end SigmaModel
