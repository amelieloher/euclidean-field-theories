module

public import SigmaModel.Proofs.Gap.OverlapStrip.Proof
public import SigmaModel.Proofs.Gap.RatioUpgrade.Closed.GapRatio

/-! `GapOverlapStrip.Stmt`: the inputs of `GapOverlapStrip.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `GapOverlapStrip.Stmt` without open inputs. -/
theorem GapOverlapStrip.proof : GapOverlapStrip.Stmt :=
  GapOverlapStrip.proof_of
    SigmaModel.GapRatio.proof

end SigmaModel
