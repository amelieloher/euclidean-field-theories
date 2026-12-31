module

public import SigmaModel.Proofs.Screen.Fixing.Closed.ScreenFixDual
public import SigmaModel.Proofs.Screen.Fixing.Limit

/-! `ScreenFix.Stmt`: the inputs of `ScreenFix.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `ScreenFix.Stmt` without open inputs. -/
theorem ScreenFix.proof : ScreenFix.Stmt :=
  ScreenFix.proof_of
    SigmaModel.ScreenFixDual.proof

end SigmaModel
