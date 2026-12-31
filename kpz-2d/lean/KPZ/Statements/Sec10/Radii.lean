module

public import KPZ.Defs.Measurements
public import KPZ.Defs.Sec09b.OneInterval
public import KPZ.Statements.Window

/-! # The three measurements at large and at bounded strong radii -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ

/-- Proposition 10.9 (Strong radii).

"There are K,C < ∞ and T₀ ≥ 2 such that the following holds. If R ≥ R_e,
T = (R/R_e)² ≥ T₀ and L ≥ K R_e 𝔯(T), then
C⁻¹ ≤ N_R/A(T) ≤ C, C⁻¹ ≤ V_R/A(T)² ≤ C, C⁻¹ ≤ Q_R/A(T)³ ≤ C."

Use a two-sided window for the cutoff d in exit units and independent choices of
planar and observation-unit noise laws. In observation units the torus side is l = L/R
and cutoff is d/√T, so the period inequality is K𝔯(T) ≤ l√T. A and 𝔯 use the planar
noise at the exit cutoff. The displayed intervals use a common C ≥ 1 and K ≥ 8, achieved
by enlarging the constants. -/
def LargeStrongRadiusMeasurements.Stmt : Prop :=
  ∀ (η : Mollifier) (Cw : ℝ), 1 ≤ Cw → ∃ K C T₀ : ℝ, 8 ≤ K ∧ 1 ≤ C ∧ 2 ≤ T₀ ∧
  ∀ (l : ℝ≥0∞), l < ⊤ →
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
  ∀ (Ωl : Type) [MeasurableSpace Ωl] (Pl : Measure Ωl) [IsProbabilityMeasure Pl]
    (ξl : NoiseSpace l → Ωl → ℝ), IsRegularWhiteNoise l ξl Pl →
  ∀ (d v : ℝ), TwoSidedWindow Cw d v →
  ∀ T : ℝ, T₀ ≤ T → K * growthRadius η d v P ξ T ≤ l.toReal * Real.sqrt T →
    let A := twoEndedGrowthSize η d v P ξ T
    let d' := d / Real.sqrt T
    ∀ μ : Measure Height, IsStationaryLaw η d' v l μ →
    spread μ / A ∈ Set.Icc C⁻¹ C ∧
    pointVariance η d' v μ Pl ξl / A ^ 2 ∈ Set.Icc C⁻¹ C ∧
    measuredNoise η d' v μ Pl ξl / A ^ 3 ∈ Set.Icc C⁻¹ C

/-- Lemma 10.10 (Bounded range).

"For every T₀ ≥ 1 there are K,C < ∞ and c > 0, depending only on T₀, u⋆ and η,
such that the following holds. If R_e ≤ R ≤ √T₀ R_e and L ≥ KR, then
1 ≤ N_R ≤ C, c ≤ V_R ≤ C, c ≤ Q_R ≤ C."

Use the two-sided window at the exit cutoff d and T ∈ [1,T₀], with l = L/R finite
and cutoff d/√T in observation units. Thus L ≥ KR is K ≤ l. No planar noise enters the
assertion. Take K ≥ 8 and C ≥ 1 by increasing the constants. -/
def BoundedStrongRadiusMeasurements.Stmt : Prop :=
  ∀ (η : Mollifier) (Cw T₀ : ℝ), 1 ≤ Cw → 1 ≤ T₀ →
  ∃ K C c : ℝ, 8 ≤ K ∧ 1 ≤ C ∧ 0 < c ∧
  ∀ (l : ℝ≥0∞), l < ⊤ →
  ∀ (Ωl : Type) [MeasurableSpace Ωl] (Pl : Measure Ωl) [IsProbabilityMeasure Pl]
    (ξl : NoiseSpace l → Ωl → ℝ), IsRegularWhiteNoise l ξl Pl →
  ∀ (d v : ℝ), TwoSidedWindow Cw d v →
  ∀ T : ℝ, T ∈ Set.Icc 1 T₀ → K ≤ l.toReal →
    let d' := d / Real.sqrt T
    ∀ μ : Measure Height, IsStationaryLaw η d' v l μ →
    spread μ ∈ Set.Icc 1 C ∧
    pointVariance η d' v μ Pl ξl ∈ Set.Icc c C ∧
    measuredNoise η d' v μ Pl ξl ∈ Set.Icc c C

end KPZ
