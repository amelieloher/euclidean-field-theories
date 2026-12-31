module

public import SigmaModel.Proofs.Stiff.PoleCoreJets.Closed.PoleCoreJets
public import SigmaModel.Proofs.Stiff.PolePolynomials.Proof

/-! `PolePolynomials.Stmt`: the inputs of `PolePolynomials.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `PolePolynomials.Stmt` without open inputs. -/
theorem PolePolynomials.proof : PolePolynomials.Stmt :=
  PolePolynomials.proof_of
    SigmaModel.PoleCoreJets.proof

end SigmaModel
