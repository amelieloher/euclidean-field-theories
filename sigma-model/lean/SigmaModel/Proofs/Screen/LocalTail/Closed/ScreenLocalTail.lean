module

public import SigmaModel.Proofs.Bg.Forms.Localisation.Pair
public import SigmaModel.Proofs.Screen.LocalTail.Proof

/-! `ScreenLocalTail.Stmt`: the inputs of `ScreenLocalTail.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `ScreenLocalTail.Stmt` without open inputs. -/
theorem ScreenLocalTail.proof : ScreenLocalTail.Stmt :=
  ScreenLocalTail.proof_of
    SigmaModel.Bg.LocalisationPair.proof

end SigmaModel
