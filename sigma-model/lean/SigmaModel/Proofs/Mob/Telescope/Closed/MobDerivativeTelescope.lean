module

public import SigmaModel.Proofs.Mob.Closeness.Closed.MobDirectionCloseness
public import SigmaModel.Proofs.Mob.ProjectionGram.Closed.MobProjectionGram
public import SigmaModel.Proofs.Mob.Telescope.Proof

/-! `MobDerivativeTelescope.Stmt`: the inputs of `MobDerivativeTelescope.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `MobDerivativeTelescope.Stmt` without open inputs. -/
theorem MobDerivativeTelescope.proof : MobDerivativeTelescope.Stmt :=
  MobDerivativeTelescope.proof_of
    SigmaModel.MobDirectionCloseness.proof
    SigmaModel.MobProjectionGram.proof

end SigmaModel
