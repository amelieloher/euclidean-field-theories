module

public import SigmaModel.Proofs.Screen.Decrease.Closed.ScreenDecrease
public import SigmaModel.Proofs.Screen.GridScore.Proof

/-! `ScreenGridProjectedScore.Stmt`: the inputs of `ScreenGridProjectedScore.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `ScreenGridProjectedScore.Stmt` without open inputs. -/
theorem ScreenGridProjectedScore.proof : ScreenGridProjectedScore.Stmt :=
  ScreenGridProjectedScore.proof_of
    SigmaModel.ScreenDecrease.proof

end SigmaModel
