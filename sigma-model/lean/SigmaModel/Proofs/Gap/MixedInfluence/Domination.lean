module

public import SigmaModel.Statements.Bg.Laws.TotalVariation
import SigmaModel.Proofs.Bg.Laws.Variation.TotalVariationReal
import Mathlib.Tactic.Linarith

/-!
# Total variation from a one-sided domination

A general lemma for `GapMixedInfluence` (P2:L5938–5944): if two probability laws satisfy
`a ν ≤ μ` on measurable events, their common mass is at least `a`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.GapMixedInfluence

/-- If `a · ν A ≤ μ A` for all measurable `A`, then the total variation is at most `1 - a`. -/
theorem tv_le_of_ofReal_mul_le {Y : Type*} [MeasurableSpace Y] (μ ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (h : ∀ A : Set Y, MeasurableSet A → ENNReal.ofReal a * ν A ≤ μ A) :
    Bg.tv μ ν ≤ ENNReal.ofReal (1 - a) := by
  have hreal : ∀ A : Set Y, MeasurableSet A → a * ν.real A ≤ μ.real A := by
    intro A hA
    have h1 := ENNReal.toReal_mono (measure_ne_top μ A) (h A hA)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal ha] at h1
  refine (Bg.TotalVariationReal.proof.{_, 0} Y ⟨μ, inferInstance⟩ ⟨ν, inferInstance⟩ (1 - a)
    (sub_nonneg.mpr ha1)).1.mpr fun A hA => ?_
  change |μ.real A - ν.real A| ≤ 1 - a
  have h1 := hreal A hA
  have h2 := hreal Aᶜ hA.compl
  rw [probReal_compl_eq_one_sub hA, probReal_compl_eq_one_sub hA] at h2
  have h3 : ν.real A ≤ 1 := measureReal_le_one
  have h4 : 0 ≤ ν.real A := measureReal_nonneg
  have h5 : (1 - a) * ν.real A ≤ 1 - a :=
    mul_le_of_le_one_right (sub_nonneg.mpr ha1) h3
  have h6 : 0 ≤ (1 - a) * ν.real A := mul_nonneg (sub_nonneg.mpr ha1) h4
  rw [abs_le]
  constructor <;> nlinarith

end SigmaModel.GapMixedInfluence
