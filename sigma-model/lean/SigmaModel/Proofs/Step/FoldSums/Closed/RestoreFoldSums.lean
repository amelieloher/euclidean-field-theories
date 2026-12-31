module

public import SigmaModel.Proofs.Step.Away.EnergyTerms
public import SigmaModel.Proofs.Step.FoldSums.Proof

/-! `RestoreFoldSums.Stmt`: the inputs of `RestoreFoldSums.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `RestoreFoldSums.Stmt` without open inputs. -/
theorem RestoreFoldSums.proof : RestoreFoldSums.Stmt :=
  RestoreFoldSums.proof_of
    SigmaModel.EnergyTerms.proof

end SigmaModel
