module

public import YMFlow.M2.Statements.Contraction
public import YMFlow.M2.Statements.Linear
public import YMFlow.M2.Proofs.ThirdGauge.TeleThm
public import YMFlow.M2.Proofs.ThirdGauge.ResetThm

/-!
# x.thirdgauge (Steps 1-2 of the proof of l.thirdorder, 10:265-307)

`Growth` and `Domain` (`ThirdGauge/Growth.lean`), `Telescope` (`ThirdGauge/TeleThm.lean`), `Reset`
(`ThirdGauge/ResetThm.lean`).
-/

public section

namespace YMFlow.M2.Proofs.ThirdGauge

/-- **x.thirdgauge**. -/
theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε),
    (_root_.YMFlow.M2.Localisation.Stmt N ε K) → (_root_.YMFlow.M2.ThirdStep.Stmt N ε K) →
    (_root_.YMFlow.M2.GaugeStep.Stmt N ε K) → (_root_.YMFlow.M2.LiftAll.Stmt N ε K) →
    (_root_.YMFlow.Covariance.Stmt N ε K) → (_root_.YMFlow.Uniform.Stmt N ε K) →
    _root_.YMFlow.M2.ThirdGauge.Stmt N ε K :=
  fun _ _ _ hL hTS hG hLift hC hU =>
    ⟨growth hL hU hC, domain hU hC, telescope hL hTS hU hC, reset hL hG hLift hC hU⟩

end YMFlow.M2.Proofs.ThirdGauge
