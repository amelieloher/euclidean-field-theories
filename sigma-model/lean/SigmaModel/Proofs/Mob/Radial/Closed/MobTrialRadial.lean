module

public import SigmaModel.Proofs.Mob.Radial.TrialRadial
public import SigmaModel.Proofs.Mob.RadialReduction.Proof

/-! MobTrialRadial, L5491–L5496 and L5521–L5524, with all inputs proved. -/

public section

namespace SigmaModel

theorem MobTrialRadial.proof : MobTrialRadial.Stmt :=
  MobTrialRadial.proof_of MobRadialReduction.proof

end SigmaModel
