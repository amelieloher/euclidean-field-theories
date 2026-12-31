module

public import SigmaModel.Proofs.Ends.Availability

/-! The registered name of `compactReplacementAvailabilityAssembly`. -/

public section

namespace SigmaModel

theorem CompactReplacementAvailability.proof_of
    (h0 : CompactReplaceFill.Stmt)
    (h1 : CompactReplacementSpread.Stmt)
    (h2 : CompactReplaceSingleSite.Stmt)
    (h3 : CompactReplacementAnnular.Stmt)
    (h4 : CompactReplacementUpper.Stmt)
    (h5 : CompactMassFill.Stmt)
    (h6 : CompactOrdinaryReplace.Stmt)
    (h7 : CompactBondWeightSum.Stmt)
    (h8 : Bg.TorusPaths.Stmt) :
    CompactReplacementAvailability.Stmt :=
  compactReplacementAvailabilityAssembly
    h0 h1 h2 h3 h4 h5 h6 h7 h8

end SigmaModel
