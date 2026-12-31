module

public import SigmaModel.Proofs.Bg.Forms.Fibres.FibreDual
public import SigmaModel.Proofs.Bg.Forms.Fibres.SmoothFormFix
public import SigmaModel.Proofs.Screen.Fixing.Dual

/-! `ScreenFixDual.Stmt`: the inputs of `ScreenFixDual.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `ScreenFixDual.Stmt` without open inputs. -/
theorem ScreenFixDual.proof : ScreenFixDual.Stmt :=
  ScreenFixDual.proof_of
    SigmaModel.Bg.FibreDual.proof
    SigmaModel.Bg.SmoothFormFix.proof

end SigmaModel
