module

public import SigmaModel.Proofs.Gap.Assembled.Closed.GapBisect
public import SigmaModel.Proofs.Gap.Resampling.Main

/-! `GapResample.Stmt`: the inputs of `GapResample.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `GapResample.Stmt` without open inputs. -/
theorem GapResample.proof : GapResample.Stmt :=
  GapResample.proof_of
    SigmaModel.GapBisect.proof

end SigmaModel
