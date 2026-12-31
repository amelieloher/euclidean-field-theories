module

public import SigmaModel.Proofs.Gap.Annulus.Separation
public import SigmaModel.Proofs.Gap.Assembled.Closed.GapOpeningCoupling

/-! `GapAnnulus.Stmt`: the inputs of `GapAnnulus.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `GapAnnulus.Stmt` without open inputs. -/
theorem GapAnnulus.proof : GapAnnulus.Stmt :=
  GapAnnulus.proof_of
    SigmaModel.GapOpeningCoupling.proof

end SigmaModel
