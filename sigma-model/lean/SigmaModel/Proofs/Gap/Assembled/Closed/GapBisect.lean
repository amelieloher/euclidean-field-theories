module

public import SigmaModel.Proofs.Gap.Assembled.Closed.GapBisectStep
public import SigmaModel.Proofs.Gap.Assembled.GapBisect
public import SigmaModel.Proofs.Gap.SiteTower.Base

/-! `GapBisect.Stmt`: the inputs of `GapBisect.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `GapBisect.Stmt` without open inputs. -/
theorem GapBisect.proof : GapBisect.Stmt :=
  GapBisect.proof_of
    SigmaModel.GapBisectStep.proof
    SigmaModel.GapBaseVariance.proof

end SigmaModel
