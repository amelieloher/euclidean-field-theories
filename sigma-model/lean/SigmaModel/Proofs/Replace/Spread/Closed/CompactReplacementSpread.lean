module

public import SigmaModel.Proofs.Replace.Sobolev.Closed.CompactReplaceRecursion
public import SigmaModel.Proofs.Replace.Spread.Proof

/-! `CompactReplacementSpread.Stmt`: the inputs of `CompactReplacementSpread.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `CompactReplacementSpread.Stmt` without open inputs. -/
theorem CompactReplacementSpread.proof : CompactReplacementSpread.Stmt :=
  CompactReplacementSpread.proof_of
    SigmaModel.CompactReplaceRecursion.proof

end SigmaModel
