module

public import SigmaModel.Statements.Lift.History
public import SigmaModel.Proofs.Tools.History.Forward

/-! The forward conditional average, `LiftHistory` (L3807–L3813). -/

public section

namespace SigmaModel

theorem LiftHistory.proof : LiftHistory.Stmt := by
  intro n hn g A b β J X _ hr
  exact ⟨Tools.liftFutureLaw_probability X g b A (by omega) hr,
    Tools.liftHat_integrable X g b A (by omega) β hr⟩

end SigmaModel
