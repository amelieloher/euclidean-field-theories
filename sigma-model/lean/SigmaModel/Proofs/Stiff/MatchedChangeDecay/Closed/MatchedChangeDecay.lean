module

public import SigmaModel.Proofs.Stiff.CentreChangeDecay.Proof
public import SigmaModel.Proofs.Stiff.GluedGeometry.Proof
public import SigmaModel.Proofs.Stiff.MatchedChangeDecay.Proof

/-! `MatchedChangeDecay.Stmt`: the inputs of `MatchedChangeDecay.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `MatchedChangeDecay.Stmt` without open inputs. -/
theorem MatchedChangeDecay.proof : MatchedChangeDecay.Stmt :=
  MatchedChangeDecay.proof_of
    SigmaModel.CentreChangeDecay.proof
    SigmaModel.GluedGeometry.proof

end SigmaModel
