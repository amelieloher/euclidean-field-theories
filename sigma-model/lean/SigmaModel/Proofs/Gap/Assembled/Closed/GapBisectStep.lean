module

public import SigmaModel.Proofs.Gap.Assembled.Closed.GapOverlap
public import SigmaModel.Proofs.Gap.Assembled.GapBisectStep
public import SigmaModel.Proofs.Gap.Placements.Proof
public import SigmaModel.Proofs.Gap.SiteTower.Proof
public import SigmaModel.Proofs.Gap.SplitVariance.Proof

/-! `GapBisectStep.Stmt`: the inputs of `GapBisectStep.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `GapBisectStep.Stmt` without open inputs. -/
theorem GapBisectStep.proof : GapBisectStep.Stmt :=
  GapBisectStep.proof_of
    SigmaModel.GapOverlap.proof
    SigmaModel.GapSplitVariance.proof
    SigmaModel.GapSiteTower.proof
    SigmaModel.GapPlacements.proof

end SigmaModel
