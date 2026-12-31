module

public import SigmaModel.Proofs.Mob.Radial.Radial
public import SigmaModel.Proofs.Mob.RadialReduction.Proof

/-! MobRadial, L5163–L5269, with the radial reduction proved. -/

public section

namespace SigmaModel

theorem MobRadial.proof : MobRadial.Stmt :=
  MobRadial.proof_of MobRadialReduction.proof

end SigmaModel
