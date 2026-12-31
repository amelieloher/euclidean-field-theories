module

public import SigmaModel.Proofs.Ends.Assembled.CompactReplacementChoices
public import SigmaModel.Proofs.Ends.MassFill.Proof
public import SigmaModel.Proofs.Ends.OrdinaryReplace.Proof

/-! `CompactReplacementChoices.Stmt`: the inputs of `CompactReplacementChoices.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `CompactReplacementChoices.Stmt` without open inputs. -/
theorem CompactReplacementChoices.proof : CompactReplacementChoices.Stmt :=
  CompactReplacementChoices.proof_of
    SigmaModel.CompactMassFill.proof
    SigmaModel.CompactOrdinaryReplace.proof

end SigmaModel
