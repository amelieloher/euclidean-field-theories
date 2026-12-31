module

public import SigmaModel.Proofs.Screen.CommTwo.Proof
public import SigmaModel.Proofs.Screen.PairWedge.Closed.ScreenPairWedge

/-! `ScreenCommTwoBound.Stmt`: the inputs of `ScreenCommTwoBound.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `ScreenCommTwoBound.Stmt` without open inputs. -/
theorem ScreenCommTwoBound.proof : ScreenCommTwoBound.Stmt :=
  ScreenCommTwoBound.proof_of
    SigmaModel.ScreenPairWedge.proof

end SigmaModel
