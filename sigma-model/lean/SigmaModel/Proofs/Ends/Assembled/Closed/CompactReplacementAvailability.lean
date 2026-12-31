module

public import SigmaModel.Proofs.Bg.Lattice.Paths.TorusPaths
public import SigmaModel.Proofs.Ends.Assembled.CompactReplacementAvailability
public import SigmaModel.Proofs.Ends.ChordSearch.WeightSum
public import SigmaModel.Proofs.Ends.MassFill.Proof
public import SigmaModel.Proofs.Ends.OrdinaryReplace.Proof
public import SigmaModel.Proofs.Replace.Annular.Closed.CompactReplacementAnnular
public import SigmaModel.Proofs.Replace.Annular.Upper
public import SigmaModel.Proofs.Replace.Boundary.SingleSite
public import SigmaModel.Proofs.Replace.Filling.Fill
public import SigmaModel.Proofs.Replace.Spread.Closed.CompactReplacementSpread

/-! `CompactReplacementAvailability.Stmt`: the inputs of `CompactReplacementAvailability.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `CompactReplacementAvailability.Stmt` without open inputs. -/
theorem CompactReplacementAvailability.proof : CompactReplacementAvailability.Stmt :=
  CompactReplacementAvailability.proof_of
    SigmaModel.CompactReplaceFill.proof
    SigmaModel.CompactReplacementSpread.proof
    SigmaModel.CompactReplaceSingleSite.proof
    SigmaModel.CompactReplacementAnnular.proof
    SigmaModel.CompactReplacementUpper.proof
    SigmaModel.CompactMassFill.proof
    SigmaModel.CompactOrdinaryReplace.proof
    SigmaModel.CompactBondWeightSum.proof
    SigmaModel.Bg.TorusPaths.proof

end SigmaModel
