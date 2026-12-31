module

public import SigmaModel.Proofs.Mob.Closeness.Closed.MobDirectionCloseness
public import SigmaModel.Proofs.Mob.DirectionGram.Pairing
public import SigmaModel.Proofs.Mob.TrialDifference.Closed.MobTrialProjectedDifference
public import SigmaModel.Proofs.Mob.TrialGradient.Closed.MobTrialGradient

/-! `MobTrialPairing.Stmt`: the inputs of `MobTrialPairing.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `MobTrialPairing.Stmt` without open inputs. -/
theorem MobTrialPairing.proof : MobTrialPairing.Stmt :=
  MobTrialPairing.proof_of
    SigmaModel.MobTrialGradient.proof
    SigmaModel.MobTrialProjectedDifference.proof
    SigmaModel.MobDirectionCloseness.proof

end SigmaModel
