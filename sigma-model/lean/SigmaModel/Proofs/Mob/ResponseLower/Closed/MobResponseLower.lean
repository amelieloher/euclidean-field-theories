module

public import SigmaModel.Proofs.FormCalc.Additive.Proof
public import SigmaModel.Proofs.Mob.ResponseLower.Proof

/-! `MobResponseLower.Stmt`: the inputs of `MobResponseLower.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `MobResponseLower.Stmt` without open inputs. -/
theorem MobResponseLower.proof : MobResponseLower.Stmt :=
  MobResponseLower.proof_of
    SigmaModel.FormCalc.ResponseAdditive.proof

end SigmaModel
