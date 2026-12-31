module

public import SigmaModel.Statements.Bg.Laws.TotalVariation
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# An event which nearly attains the total variation distance, for `GapLocalSum` (P2:L5879–5884)

General lemma, without the hypotheses of `GapLocalSum`. It replaces the variation of one conditional
law by the difference of the probabilities of one fixed event, so that no measurability of a
variation is needed when a law is written as a mixture.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.GapLocalSum

/-- For two probability laws some event nearly attains the total variation distance of L303. -/
theorem exists_event_near_tv {Ω : Type*} [MeasurableSpace Ω] (μ ν : Measure Ω)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {δ : ℝ} (hδ : 0 < δ) :
    ∃ A : Set Ω, MeasurableSet A ∧ (Bg.tv μ ν).toReal ≤ |μ.real A - ν.real A| + δ := by
  by_cases hsmall : (Bg.tv μ ν).toReal ≤ δ
  · exact ⟨∅, MeasurableSet.empty, by simpa using hsmall⟩
  by_contra hno
  push Not at hsmall hno
  have hle : Bg.tv μ ν ≤ ENNReal.ofReal ((Bg.tv μ ν).toReal - δ) := by
    refine iSup₂_le fun A hA => ?_
    have h1 : |μ.real A - ν.real A| ≤ (Bg.tv μ ν).toReal - δ := by
      linarith [hno A hA]
    refine le_trans ?_ (ENNReal.ofReal_le_ofReal h1)
    have ha := measure_ne_top μ A
    have hb := measure_ne_top ν A
    unfold Measure.real
    rcases le_total (μ A) (ν A) with h | h
    · have hr := ENNReal.toReal_mono hb h
      rw [tsub_eq_zero_of_le h, zero_add, abs_sub_comm, abs_of_nonneg (by linarith),
        ← ENNReal.toReal_sub_of_le h hb, ENNReal.ofReal_toReal (ENNReal.sub_ne_top hb)]
    · have hr := ENNReal.toReal_mono ha h
      rw [tsub_eq_zero_of_le h, add_zero, abs_of_nonneg (by linarith),
        ← ENNReal.toReal_sub_of_le h ha, ENNReal.ofReal_toReal (ENNReal.sub_ne_top ha)]
  have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rw [ENNReal.toReal_ofReal (by linarith)] at h2
  linarith

end SigmaModel.GapLocalSum
