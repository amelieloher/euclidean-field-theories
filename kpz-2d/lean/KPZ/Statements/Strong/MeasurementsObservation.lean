module

public import KPZ.Defs.Observation.Measurements
public import KPZ.Defs.Sec09b.OneInterval
public import KPZ.Statements.Window

/-!
# Paper 2, Proposition 7.10 and Lemma 7.11 for a law of observation times with an atom at one

The measurements are defined for a law ν of observation times
(`KPZ.Observation.pointVariance ν`, `KPZ.Observation.measuredNoise ν`, `Defs/Observation`); the
single time of papers 1 and 2 is `ν = δ₁` (`KPZ.Strong.LargeRadiiWindow.Stmt`,
`KPZ.Strong.RadiiOfOrderOne.Stmt`), the combined paper's law is `ν = β`. The proofs of Proposition 7.10 and
Lemma 7.11 (`paper-strong/sections/07-measurements.tex:601–686`) bound the variance from above at every
observation time and from below at the time `R²` only (Proposition 7.9 gives the lower bound on
`κ_T` at the end time `T`). So they apply to every law ν of observation times in `(0, 1]` (units of
`R`) with an atom at one, with constants that depend on a lower bound `a₀` of that atom. This covers
δ₁ (atom 1) and β (atom `e⁻¹`). These two statements are extensions, not printed results.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.Strong

/-- **Proposition 7.10 of paper 2 for every law of observation times with an atom at one.**

The statement of `KPZ.Strong.LargeRadiiWindow.Stmt` (`KPZ.LargeStrongRadiusMeasurements.Stmt` of the combined paper,
Proposition 10.9) with the measurements observed at a law ν of times in `(0, 1]` (units of the
radius) that gives mass at least `a₀ > 0` to the time one. The constants depend on `Cw`, `η` and `a₀`
only. Not a printed statement: paper 2 observes at `ν = δ₁`. -/
def LargeRadiiAt.Stmt : Prop :=
  ∀ (η : Mollifier) (Cw a₀ : ℝ), 1 ≤ Cw → 0 < a₀ → ∃ K C T₀ : ℝ, 8 ≤ K ∧ 1 ≤ C ∧ 2 ≤ T₀ ∧
  ∀ ν : Measure ℝ, Observation.IsObservationLaw 1 ν → ENNReal.ofReal a₀ ≤ ν {1} →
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
    Observation.pointVariance ν η d' v μ Pl ξl / A ^ 2 ∈ Set.Icc C⁻¹ C ∧
    Observation.measuredNoise ν η d' v μ Pl ξl / A ^ 3 ∈ Set.Icc C⁻¹ C

/-- **Lemma 7.11 of paper 2 for every law of observation times with an atom at one.**

The statement of `KPZ.Strong.RadiiOfOrderOne.Stmt` with the measurements observed at a law ν of
times in `(0, 1]` (units of the radius) that gives mass at least `a₀ > 0` to the time one. The
constants depend on `V'`, `T₀`, `η` and `a₀` only. Not a printed statement. -/
def RadiiOfOrderOneAt.Stmt : Prop :=
  ∀ (η : Mollifier) (V' T₀ a₀ : ℝ), 1 ≤ V' → 1 ≤ T₀ → 0 < a₀ →
  ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧
  ∀ ν : Measure ℝ, Observation.IsObservationLaw 1 ν → ENNReal.ofReal a₀ ≤ ν {1} →
  ∀ (l : ℝ≥0∞) (Ωl : Type) [MeasurableSpace Ωl] (Pl : Measure Ωl) [IsProbabilityMeasure Pl]
    (ξl : NoiseSpace l → Ωl → ℝ), IsRegularWhiteNoise l ξl Pl →
  ∀ (ε v : ℝ), TwoSidedWindow V' ε v →
  ∀ (R L : ℝ), 1 ≤ R → R ≤ Real.sqrt T₀ → l = ENNReal.ofReal (L / R) → C ≤ L →
    let d := ε / R
    ∀ μ : Measure Height, IsStationaryLaw η d v l μ →
    spread μ ∈ Set.Icc 1 C ∧
    Observation.pointVariance ν η d v μ Pl ξl ∈ Set.Icc c C ∧
    Observation.measuredNoise ν η d v μ Pl ξl ∈ Set.Icc c C

end KPZ.Strong
