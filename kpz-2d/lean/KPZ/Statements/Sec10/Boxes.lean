module

public import KPZ.Defs.Sec09b.OneInterval
public import KPZ.Statements.Window
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-! # Two-ended heights on the torus at the planar growth scale -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ

/-- Lemma 10.2 (Boxes on the torus).

"There is K such that for t ≥ 2, l ≥ K𝔯(t), α > 0 and 1 ≤ p < ∞,
‖supₓ,ᵧ |𝔉ˡₜ(𝔯(t)x,𝔯(t)y) − γ̄t|/(1+|x|+|y|)^α‖ₚ ≤ C(p,α) A(t)."

Use the Section 9 two-sided window, a finite torus with l ≥ 8, and a separate planar noise
for A, 𝔯 and γ̄. Time translation gives the same assertion on [s,s+t]. The supremum is in
ℝ≥0∞ with a.e. measurability and a finite norm. K is uniform in α and p. -/
def PeriodicBoxBounds.Stmt : Prop :=
  ∀ (η : Mollifier) (Cw : ℝ), 1 ≤ Cw → ∃ K : ℝ, 1 ≤ K ∧
  ∀ (α p : ℝ), 0 < α → 1 ≤ p → ∃ C : ℝ, 0 < C ∧
  ∀ (l : ℝ≥0∞), 8 ≤ l → l < ⊤ →
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
  ∀ (Ωl : Type) [MeasurableSpace Ωl] (Pl : Measure Ωl) [IsProbabilityMeasure Pl]
    (ξl : NoiseSpace l → Ωl → ℝ), IsRegularWhiteNoise l ξl Pl →
  ∀ (d v : ℝ), TwoSidedWindow Cw d v →
  ∀ (s t : ℝ), 2 ≤ t → K * growthRadius η d v P ξ t ≤ l.toReal →
    let r := growthRadius η d v P ξ t
    let X := fun ω => ⨆ x : Plane, ⨆ y : Plane, ENNReal.ofReal
      (|twoEndedHeight η d v ξl s (s + t) (r • x) (r • y) ω - velocity η d v P ξ * t| /
        (1 + ‖x‖ + ‖y‖) ^ α)
    MemLp X (ENNReal.ofReal p) Pl ∧
      eLpNorm X (ENNReal.ofReal p) Pl ≤ ENNReal.ofReal (C * twoEndedGrowthSize η d v P ξ t)

/-- Lemma 10.3 (High values on the torus).

"For every M > 0 there are K_M, T_M < ∞ and c_M > 0 such that for t ≥ T_M and l ≥ K_M𝔯(t),
P[𝔉ˡₜ(0,0) > γ̄t + M A(t)] ≥ c_M."

Use the same window and separate planar noise as for `PeriodicBoxBounds`. Time translation
gives the same bound on [s,s+t]. Take T_M ≥ 2 and K_M ≥ 1 by increasing the thresholds. -/
def PeriodicHighValues.Stmt : Prop :=
  ∀ (η : Mollifier) (Cw M : ℝ), 1 ≤ Cw → 0 < M →
  ∃ K T₀ c : ℝ, 1 ≤ K ∧ 2 ≤ T₀ ∧ 0 < c ∧
  ∀ (l : ℝ≥0∞), 8 ≤ l → l < ⊤ →
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
  ∀ (Ωl : Type) [MeasurableSpace Ωl] (Pl : Measure Ωl) [IsProbabilityMeasure Pl]
    (ξl : NoiseSpace l → Ωl → ℝ), IsRegularWhiteNoise l ξl Pl →
  ∀ (d v : ℝ), TwoSidedWindow Cw d v →
  ∀ (s t : ℝ), T₀ ≤ t → K * growthRadius η d v P ξ t ≤ l.toReal →
    ENNReal.ofReal c ≤ Pl {ω | velocity η d v P ξ * t + M * twoEndedGrowthSize η d v P ξ t <
      twoEndedHeight η d v ξl s (s + t) 0 0 ω}

end KPZ
