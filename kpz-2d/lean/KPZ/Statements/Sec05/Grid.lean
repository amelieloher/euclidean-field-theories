module

public import KPZ.Statements.Sec05.Basic
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Lemma 5.9: pairs at distance `h`

The setting is in Section 5.3.

Used by: Proposition 5.10 (Step 3 of the proof: the probability that two independent positions
drawn from `m̄_0` are within `h`, and the Gaussian of the lifted means at `B = S`),
Proposition 5.13 (Step 1 of the proof: the first bound for `|Δ_D|`; Step 2: incoming distances).

Pure analysis: no noise, no flow.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace KPZ

/-- **Lemma 5.9** (Pairs at distance `h`).

"There is `C`, depending only on `η`, such that for all finite positive measures `A₁, A₂` and every
probability `A` on `𝕋_l`, `0 < h ≤ 1` and `1 ≤ B ≤ 2`,
`(A₁ ⊗ A₂){|y - z| ≤ h} ≤ C h² √(R_h(A₁) R_h(A₂))`,
`∬ e^{-|ŷ - ẑ|²/(16h²)} Â(dŷ) Â(dẑ) ≤ C h² R_h(A)`."

Differences of form:
* Measures on `𝕋_l` are measures on the plane; every quantity depends only on their images on
  `𝕋_l` (`|y - z|` is `torusNorm l (y - z)`, `R_h` is `pairDensity` with `ρ_h` periodised, `Â` is
  `liftedMeans l B A`).
* The first left side is a measure in `[0, ∞]`; finiteness is part of the bound. `1 ≤ l < ∞`
  (Section 5.1). -/
def PairsAtDistance.Stmt : Prop :=
  ∀ η : Mollifier, ∃ C : ℝ, ∀ l : ℝ≥0∞, 1 ≤ l → l < ⊤ → ∀ h : ℝ, 0 < h → h ≤ 1 →
    (∀ A₁ A₂ : Measure Plane, IsFiniteMeasure A₁ → IsFiniteMeasure A₂ →
      (A₁.prod A₂) {p | torusNorm l (p.1 - p.2) ≤ h} ≤
        ENNReal.ofReal (C * h ^ 2 *
          Real.sqrt (pairDensity η l h A₁ * pairDensity η l h A₂))) ∧
    ∀ A : Measure Plane, IsProbabilityMeasure A → ∀ B : ℝ, 1 ≤ B → B ≤ 2 →
      ∫ y, ∫ z, Real.exp (-torusNorm l (y - z) ^ 2 / (16 * h ^ 2)) ∂liftedMeans l B A
          ∂liftedMeans l B A ≤
        C * h ^ 2 * pairDensity η l h A

end KPZ
