module

public import SigmaModel.Proofs.Mob.Closeness.Proof
public import SigmaModel.Proofs.Mob.Radial.Closed.MobRadial

/-! `MobDirectionCloseness.Stmt`: the inputs of `MobDirectionCloseness.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `MobDirectionCloseness.Stmt` without open inputs. -/
theorem MobDirectionCloseness.proof : MobDirectionCloseness.Stmt :=
  MobDirectionCloseness.proof_of
    SigmaModel.MobRadial.proof

end SigmaModel
