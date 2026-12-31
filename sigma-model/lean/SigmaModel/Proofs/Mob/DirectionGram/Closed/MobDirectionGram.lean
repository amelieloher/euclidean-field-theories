module

public import SigmaModel.Proofs.Mob.DirectionGram.Proof
public import SigmaModel.Proofs.Mob.Telescope.Closed.MobDerivativeTelescope

/-! `MobDirectionGram.Stmt`: the inputs of `MobDirectionGram.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `MobDirectionGram.Stmt` without open inputs. -/
theorem MobDirectionGram.proof : MobDirectionGram.Stmt :=
  MobDirectionGram.proof_of
    SigmaModel.MobDerivativeTelescope.proof

end SigmaModel
