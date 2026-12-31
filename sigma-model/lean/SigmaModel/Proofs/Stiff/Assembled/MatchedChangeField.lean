module

public import SigmaModel.Proofs.Stiff.MatchedParts.Assembly

/-! The registered name of `matchedChangeField_of`. -/

public section

namespace SigmaModel

theorem MatchedChangeField.proof_of
    (h0 : MatchedChangeValue.Stmt)
    (h1 : MatchedChangeDecay.Stmt) :
    MatchedChangeField.Stmt :=
  matchedChangeField_of h0 h1

end SigmaModel
