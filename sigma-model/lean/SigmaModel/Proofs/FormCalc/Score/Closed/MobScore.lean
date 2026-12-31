module

public import SigmaModel.Proofs.Bg.Forms.Complexify.Proof
public import SigmaModel.Proofs.FormCalc.Score.MobScore

/-! `FormCalc.MobScore.Stmt`: the inputs of `FormCalc.MobScore.proof_of` are proved. -/

public section

namespace SigmaModel.FormCalc

/-- `MobScore.Stmt` without open inputs. -/
theorem MobScore.proof : MobScore.Stmt :=
  MobScore.proof_of
    SigmaModel.Bg.FormComplexify.proof

end SigmaModel.FormCalc
