module

public import SigmaModel.Proofs.Screen.Bad.Replace
public import SigmaModel.Proofs.Screen.GridRotation.Closed.ScreenGridRotation

/-! `ScreenBadReplace.Stmt`: the inputs of `ScreenBadReplace.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `ScreenBadReplace.Stmt` without open inputs. -/
theorem ScreenBadReplace.proof : ScreenBadReplace.Stmt :=
  ScreenBadReplace.proof_of
    SigmaModel.ScreenGridRotation.proof

end SigmaModel
