module

public import SigmaModel.Statements.Mob.Assembly

/-! t.mob: Theorem D from the named statements, through the checked assembly `mobAssembly`. -/

public section

namespace SigmaModel

/-- Theorem D (t.mob), with inputs that are proved elsewhere. -/
theorem TheoremD.proof_of
    (hLocalLower : MobConditionalLower.Stmt)
    (hLower : MobResponseLower.Stmt)
    (hCutoffUpper : MobCutoffUpper.Stmt)
    (hUpper : MobResponseUpper.Stmt)
    (hZero : MobZeroMomentum.Stmt) :
    TheoremD.Stmt :=
  mobAssembly hLocalLower hLower hCutoffUpper hUpper hZero

end SigmaModel
