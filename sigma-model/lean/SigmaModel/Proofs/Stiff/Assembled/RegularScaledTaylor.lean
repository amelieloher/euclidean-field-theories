module

public import SigmaModel.Proofs.Stiff.RegularJets.Assembly

/-! The registered name of `regularScaledTaylor_of`. -/

public section

namespace SigmaModel

theorem RegularScaledTaylor.proof_of
    (h0 : PolePolynomials.Stmt)
    (h1 : PoleStiffness.Stmt)
    (h2 : ScaledLaw.Stmt)
    (h3 : ScaledRemainder.Stmt) :
    RegularScaledTaylor.Stmt :=
  regularScaledTaylor_of h0 h1 h2 h3

end SigmaModel
