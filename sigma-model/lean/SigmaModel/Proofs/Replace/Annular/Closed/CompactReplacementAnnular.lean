module

public import SigmaModel.Proofs.Compact.Increment.Closed.CompactEnergyIncrement
public import SigmaModel.Proofs.Replace.Annular.Annular

/-! `CompactReplacementAnnular.Stmt`: the inputs of `CompactReplacementAnnular.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `CompactReplacementAnnular.Stmt` without open inputs. -/
theorem CompactReplacementAnnular.proof : CompactReplacementAnnular.Stmt :=
  CompactReplacementAnnular.proof_of
    SigmaModel.CompactEnergyIncrement.proof

end SigmaModel
