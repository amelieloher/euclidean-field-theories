module

public import KPZ.Defs.Measurements
public import KPZ.Defs.Growth

/-! # Theorem A(iii) and the uniform reciprocal-coupling bound -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ

/-- Theorem A(iii), including the last assertion of
Theorem A. For R ≥ R_e, T = (R/R_e)² and KR_e√(T A(T∨2)) ≤ L, each of
N_R/A(T∨2), V_R/A(T∨2)², Q_R/A(T∨2)³ and g_R belongs to [C⁻¹,C].
Consequently |g_R⁻¹ − (2π/v − log(R/ε))₊| ≤ C both for ε ≤ R ≤ min(R_e,L)
and for R as in (iii), where g_R is positive, so that the inverse is that of the paper.

Take η, then u₀, then u⋆, then v₀, then C,K. The constants a,θ,C₀ and δ,c⋆ pertain
to parts (i) and (ii); the bounds here involve none of them. A is computed on the plane
with any white noise, as in Theorem A(ii). The torus noise is a regular white noise
in observation units; l = L/R types that noise (written as an equality since the
physical parameters are quantified after the noise). The hypotheses l < ∞ and R > 0
express the standing finite torus and positive radius. The conclusion applies to
every stationary law at the observation parameters. `StationaryLaw` gives existence and
uniqueness there. -/
def StrongCouplingMeasurements.Stmt : Prop :=
  ∀ η : Mollifier, ∃ u₀ : ℝ, 0 < u₀ ∧
  ∀ uStar : ℝ, 0 < uStar → uStar ≤ u₀ → ∃ v₀ : ℝ, 0 < v₀ ∧
  ∃ C K : ℝ, 1 ≤ C ∧ 1 ≤ K ∧
  ∀ (l : ℝ≥0∞), l < ⊤ →
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : NoiseSpace ⊤ → Ω → ℝ), IsWhiteNoise ⊤ ξ P →
  ∀ (Ωl : Type) [MeasurableSpace Ωl] (Pl : Measure Ωl) [IsProbabilityMeasure Pl]
    (ξl : NoiseSpace l → Ωl → ℝ), IsRegularWhiteNoise l ξl Pl →
  ∀ (v ε L R : ℝ), 0 < v → v ≤ v₀ → 0 < ε → ε ≤ L → 0 < R →
    l = ENNReal.ofReal (L / R) →
    let Re := exitRadius η v uStar ε
    let T := (R / Re) ^ 2
    let A := growthSize η v uStar P ξ (max T 2)
    let d := ε / R
    ∀ μ : Measure Height, IsStationaryLaw η d v l μ →
    let g := measuredCoupling η d v μ Pl ξl
    let err := |g⁻¹ - max (2 * Real.pi / v - Real.log (R / ε)) 0|
    (Re ≤ R → K * Re * Real.sqrt (T * A) ≤ L →
      spread μ / A ∈ Set.Icc C⁻¹ C ∧
      pointVariance η d v μ Pl ξl / A ^ 2 ∈ Set.Icc C⁻¹ C ∧
      measuredNoise η d v μ Pl ξl / A ^ 3 ∈ Set.Icc C⁻¹ C ∧
      g ∈ Set.Icc C⁻¹ C ∧ err ≤ C) ∧
    (ε ≤ R → R ≤ min Re L → 0 < g ∧ err ≤ C)

end KPZ
