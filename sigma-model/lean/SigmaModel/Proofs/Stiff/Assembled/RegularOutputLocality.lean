module

public import SigmaModel.Proofs.Stiff.RegularAgreement.Locality

/-! The registered name of `regularOutputLocality_of`. -/

public section

namespace SigmaModel

theorem RegularOutputLocality.proof_of
    (h0 : PairFreeEnergy.Stmt)
    (h1 : RegularFreeEnergy.Stmt)
    (h2 : OutputJetLimit.Stmt) :
    RegularOutputLocality.Stmt :=
  regularOutputLocality_of h0 h1 h2

end SigmaModel
