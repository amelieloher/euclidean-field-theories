module

public import SigmaModel.Proofs.Screen.GridRotation.Proof
public import SigmaModel.Proofs.Screen.GridScore.Closed.ScreenGridProjectedScore

/-! `ScreenGridRotation.Stmt`: the inputs of `ScreenGridRotation.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `ScreenGridRotation.Stmt` without open inputs. -/
theorem ScreenGridRotation.proof : ScreenGridRotation.Stmt :=
  ScreenGridRotation.proof_of
    SigmaModel.ScreenGridProjectedScore.proof

end SigmaModel
