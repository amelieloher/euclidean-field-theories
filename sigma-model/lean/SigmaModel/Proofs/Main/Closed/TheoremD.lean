module

public import SigmaModel.Proofs.Main.TheoremD
public import SigmaModel.Proofs.Mob.ConditionalLower.Closed.MobConditionalLower
public import SigmaModel.Proofs.Mob.CutoffUpper.Closed.MobCutoffUpper
public import SigmaModel.Proofs.Mob.ResponseLower.Closed.MobResponseLower
public import SigmaModel.Proofs.Mob.ResponseUpper.Proof
public import SigmaModel.Proofs.Mob.ZeroMomentum.Proof

/-! `TheoremD.Stmt`: the inputs of `TheoremD.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `TheoremD.Stmt` without open inputs. -/
theorem TheoremD.proof : TheoremD.Stmt :=
  TheoremD.proof_of
    SigmaModel.MobConditionalLower.proof
    SigmaModel.MobResponseLower.proof
    SigmaModel.MobCutoffUpper.proof
    SigmaModel.MobResponseUpper.proof
    SigmaModel.MobZeroMomentum.proof

end SigmaModel
