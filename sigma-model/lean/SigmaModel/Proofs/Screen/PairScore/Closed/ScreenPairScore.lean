module

public import SigmaModel.Proofs.Bg.Forms.Complexify.Proof
public import SigmaModel.Proofs.FormCalc.Cost.TraceRatio
public import SigmaModel.Proofs.FormCalc.Cutoffs.CutoffFamily
public import SigmaModel.Proofs.FormCalc.Cutoffs.HodgeNormDual
public import SigmaModel.Proofs.FormCalc.Restrict.Proof
public import SigmaModel.Proofs.FormCalc.Subdivision.CostSub
public import SigmaModel.Proofs.FormCalc.TwoRotations.Proof
public import SigmaModel.Proofs.Screen.Hole.Proof
public import SigmaModel.Proofs.Screen.PairScore.Proof

/-! `ScreenPairScore.Stmt`: the inputs of `ScreenPairScore.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `ScreenPairScore.Stmt` without open inputs. -/
theorem ScreenPairScore.proof : ScreenPairScore.Stmt :=
  ScreenPairScore.proof_of
    SigmaModel.FormCalc.CutoffFamily.proof
    SigmaModel.FormCalc.HodgeRestrict.proof
    SigmaModel.FormCalc.HodgeNormDual.proof
    SigmaModel.FormCalc.RotationScore.proof
    SigmaModel.Bg.FormComplexify.proof
    SigmaModel.FormCalc.CostSub.proof
    SigmaModel.FormCalc.TraceRatioBounds.proof
    SigmaModel.ScreenHole.proof

end SigmaModel
