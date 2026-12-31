module

public import SigmaModel.Proofs.Screen.CommOne.Bound
public import SigmaModel.Proofs.Screen.PairScore.Closed.ScreenPairScore

/-! `ScreenCommOneBound.Stmt`: the inputs of `ScreenCommOneBound.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `ScreenCommOneBound.Stmt` without open inputs. -/
theorem ScreenCommOneBound.proof : ScreenCommOneBound.Stmt :=
  ScreenCommOneBound.proof_of
    SigmaModel.ScreenPairScore.proof

end SigmaModel
