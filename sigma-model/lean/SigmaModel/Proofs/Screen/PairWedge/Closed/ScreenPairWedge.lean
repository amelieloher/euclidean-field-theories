module

public import SigmaModel.Proofs.Bg.Forms.Complexify.Proof
public import SigmaModel.Proofs.FormCalc.Cutoffs.CutoffFamily
public import SigmaModel.Proofs.FormCalc.Cutoffs.HodgeNormDual
public import SigmaModel.Proofs.FormCalc.Restrict.Proof
public import SigmaModel.Proofs.FormCalc.TwoRotations.Proof
public import SigmaModel.Proofs.Screen.PairWedge.Proof

/-! `ScreenPairWedge.Stmt`: the inputs of `ScreenPairWedge.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `ScreenPairWedge.Stmt` without open inputs. -/
theorem ScreenPairWedge.proof : ScreenPairWedge.Stmt :=
  ScreenPairWedge.proof_of
    SigmaModel.FormCalc.CutoffFamily.proof
    SigmaModel.FormCalc.HodgeRestrict.proof
    SigmaModel.FormCalc.HodgeNormDual.proof
    SigmaModel.FormCalc.TwoRotations.proof
    SigmaModel.Bg.FormComplexify.proof

end SigmaModel
