module

public import SigmaModel.Proofs.Stiff.Assembled.MatchedChangeField
public import SigmaModel.Proofs.Stiff.MatchedChangeDecay.Closed.MatchedChangeDecay
public import SigmaModel.Proofs.Stiff.MatchedChangeValue.Final

/-! `MatchedChangeField.Stmt`: the inputs of `MatchedChangeField.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `MatchedChangeField.Stmt` without open inputs. -/
theorem MatchedChangeField.proof : MatchedChangeField.Stmt :=
  MatchedChangeField.proof_of
    SigmaModel.MatchedChangeValue.proof
    SigmaModel.MatchedChangeDecay.proof

end SigmaModel
