module

public import SigmaModel.Proofs.Replace.Annular.Closed.CompactReplacementAnnular
public import SigmaModel.Proofs.Replace.Annular.Upper
public import SigmaModel.Proofs.Replace.Boundary.SingleSite
public import SigmaModel.Proofs.Replace.Filling.Fill
public import SigmaModel.Proofs.Replace.Replacement.Replacement
public import SigmaModel.Proofs.Replace.Spread.Closed.CompactReplacementSpread

/-! `CompactReplacement.Stmt`: the inputs of `CompactReplacement.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `CompactReplacement.Stmt` without open inputs. -/
theorem CompactReplacement.proof : CompactReplacement.Stmt :=
  CompactReplacement.proof_of
    SigmaModel.CompactReplaceFill.proof
    SigmaModel.CompactReplacementSpread.proof
    SigmaModel.CompactReplaceSingleSite.proof
    SigmaModel.CompactReplacementAnnular.proof
    SigmaModel.CompactReplacementUpper.proof

end SigmaModel
