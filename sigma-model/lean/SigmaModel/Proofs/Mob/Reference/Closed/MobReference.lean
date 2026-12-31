module

public import SigmaModel.Proofs.Mob.Reference.Proof
public import SigmaModel.Proofs.Spin.ErrorFields.Closed.SpinErrorFields

/-! `MobReference.Stmt`: the inputs of `MobReference.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `MobReference.Stmt` without open inputs. -/
theorem MobReference.proof : MobReference.Stmt :=
  MobReference.proof_of
    SigmaModel.SpinErrorFields.proof

end SigmaModel
