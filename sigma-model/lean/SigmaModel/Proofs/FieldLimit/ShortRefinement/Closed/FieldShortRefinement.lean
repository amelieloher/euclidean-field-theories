module

public import SigmaModel.Proofs.FieldLimit.Scale.Closed.FieldTransfer
public import SigmaModel.Proofs.FieldLimit.ShortRefinement.Proof
public import SigmaModel.Proofs.Mob.DirectionGram.Closed.MobDirectionGram
public import SigmaModel.Proofs.Mob.RadialReduction.Proof

/-! `FieldShortRefinement.Stmt`: the inputs of `FieldShortRefinement.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `FieldShortRefinement.Stmt` without open inputs. -/
theorem FieldShortRefinement.proof : FieldShortRefinement.Stmt :=
  FieldShortRefinement.proof_of
    SigmaModel.MobRadialReduction.proof
    SigmaModel.MobDirectionGram.proof
    SigmaModel.FieldTransfer.proof

end SigmaModel
