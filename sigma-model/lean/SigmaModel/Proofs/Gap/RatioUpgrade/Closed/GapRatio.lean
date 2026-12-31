module

public import SigmaModel.Proofs.Gap.Annulus.Closed.GapAnnulus
public import SigmaModel.Proofs.Gap.Annulus.Closed.GapRingEntropyBase
public import SigmaModel.Proofs.Gap.RatioPolynomial.Closed.GapRatioPolynomial
public import SigmaModel.Proofs.Gap.RatioUpgrade.Ratio
public import SigmaModel.Proofs.Gap.RingEntropyStep.Proof

/-! `GapRatio.Stmt`: the inputs of `GapRatio.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `GapRatio.Stmt` without open inputs. -/
theorem GapRatio.proof : GapRatio.Stmt :=
  GapRatio.proof_of
    SigmaModel.GapAnnulus.proof
    SigmaModel.GapRingEntropyBase.proof
    SigmaModel.GapRatioPolynomial.proof
    SigmaModel.GapRingEntropyStep.proof

end SigmaModel
