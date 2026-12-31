module

public import SigmaModel.Proofs.Bg.Forms.Complexify.Proof
public import SigmaModel.Proofs.Screen.CommOne.Closed.ScreenCommOneBound
public import SigmaModel.Proofs.Screen.CommTwo.Closed.ScreenCommTwoBound
public import SigmaModel.Proofs.Screen.Decrease.Proof

/-! `ScreenDecrease.Stmt`: the inputs of `ScreenDecrease.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `ScreenDecrease.Stmt` without open inputs. -/
theorem ScreenDecrease.proof : ScreenDecrease.Stmt :=
  ScreenDecrease.proof_of
    SigmaModel.Bg.FormComplexify.proof
    SigmaModel.ScreenCommTwoBound.proof
    SigmaModel.ScreenCommOneBound.proof

end SigmaModel
