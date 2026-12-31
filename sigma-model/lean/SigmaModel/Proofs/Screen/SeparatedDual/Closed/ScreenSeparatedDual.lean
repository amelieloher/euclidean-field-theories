module

public import SigmaModel.Proofs.FormCalc.Cutoffs.CutoffFamily
public import SigmaModel.Proofs.FormCalc.Cutoffs.HodgeNormDual
public import SigmaModel.Proofs.FormCalc.Restrict.Proof
public import SigmaModel.Proofs.Screen.Interior.InverseMeasurable
public import SigmaModel.Proofs.Screen.SeparatedDual.Proof

/-! `ScreenSeparatedDual.Stmt`: the inputs of `ScreenSeparatedDual.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `ScreenSeparatedDual.Stmt` without open inputs. -/
theorem ScreenSeparatedDual.proof : ScreenSeparatedDual.Stmt :=
  ScreenSeparatedDual.proof_of
    SigmaModel.FormCalc.CutoffFamily.proof
    SigmaModel.FormCalc.HodgeRestrict.proof
    SigmaModel.FormCalc.HodgeNormDual.proof
    SigmaModel.ScreenInverseMeasurable.proof

end SigmaModel
