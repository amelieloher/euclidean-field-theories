module

public import SigmaModel.Proofs.Cost.AngleChord.Closed.CostAngleChord
public import SigmaModel.Proofs.Cost.AngleTensor.Closed.CostAngleTensor
public import SigmaModel.Proofs.Mob.MeanCloseness.Closed.MobMeanCloseness
public import SigmaModel.Proofs.Mob.Nested.Closed.MobObservedDirection
public import SigmaModel.Proofs.Mob.ProjectionGram.Proof

/-! `MobProjectionGram.Stmt`: the inputs of `MobProjectionGram.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `MobProjectionGram.Stmt` without open inputs. -/
theorem MobProjectionGram.proof : MobProjectionGram.Stmt :=
  MobProjectionGram.proof_of
    SigmaModel.MobMeanCloseness.proof
    SigmaModel.MobObservedDirection.proof
    SigmaModel.CostAngleChord.proof
    SigmaModel.CostAngleTensor.proof

end SigmaModel
