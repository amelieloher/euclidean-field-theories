module

public import SigmaModel.Proofs.Stiff.PoleCoreJets.Closed.PoleCoreJets
public import SigmaModel.Proofs.Stiff.PolePolynomials.Closed.PolePolynomials
public import SigmaModel.Proofs.Stiff.ScaledRemainder.Proof

/-! `ScaledRemainder.Stmt`: the inputs of `ScaledRemainder.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `ScaledRemainder.Stmt` without open inputs. -/
theorem ScaledRemainder.proof : ScaledRemainder.Stmt :=
  ScaledRemainder.proof_of
    SigmaModel.PoleCoreJets.proof
    SigmaModel.PolePolynomials.proof

end SigmaModel
