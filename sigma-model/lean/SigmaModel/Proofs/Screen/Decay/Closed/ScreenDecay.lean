module

public import SigmaModel.Proofs.Screen.Bad.Closed.ScreenBadProbability
public import SigmaModel.Proofs.Screen.Decay.Decay
public import SigmaModel.Proofs.Screen.Entry.Closed.ScreenEntry

/-! `ScreenDecay.Stmt`: the inputs of `ScreenDecay.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `ScreenDecay.Stmt` without open inputs. -/
theorem ScreenDecay.proof : ScreenDecay.Stmt :=
  ScreenDecay.proof_of
    SigmaModel.ScreenEntry.proof
    SigmaModel.ScreenBadProbability.proof

end SigmaModel
