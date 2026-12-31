module

public import SigmaModel.Statements.Bg.Laws.TotalVariation
public import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Means of bounded functions and the total variation distance, for `CalReverseMGF`

General lemma, without the hypotheses of `CalReverseMGF`: for two probability laws the means of a
function bounded by one differ by at most twice the total variation distance of L303.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.CalReverseMGF

variable {Ω : Type*} [MeasurableSpace Ω] (μ ν : Measure Ω) [IsProbabilityMeasure μ]
  [IsProbabilityMeasure ν]

/-- The probabilities of one event differ by at most the total variation distance. -/
theorem abs_real_sub_le_tv {A : Set Ω} (hA : MeasurableSet A) :
    abs (μ.real A - ν.real A) ≤ (Bg.tv μ ν).toReal := by
  have hfin : Bg.tv μ ν ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, ENNReal.one_ne_top⟩)
      (iSup₂_le fun B _ => ?_)
    exact add_le_add (tsub_le_self.trans prob_le_one) (tsub_le_self.trans prob_le_one)
  have h : (μ A - ν A) + (ν A - μ A) ≤ Bg.tv μ ν :=
    le_iSup₂_of_le (f := fun B _ => (μ B - ν B) + (ν B - μ B)) A hA le_rfl
  have ha := measure_ne_top μ A
  have hb := measure_ne_top ν A
  have h' := ENNReal.toReal_mono hfin h
  rw [ENNReal.toReal_add (ENNReal.sub_ne_top ha) (ENNReal.sub_ne_top hb)] at h'
  refine le_trans ?_ h'
  unfold Measure.real
  rcases le_total (μ A) (ν A) with hle | hle
  · have hr := ENNReal.toReal_mono hb hle
    rw [tsub_eq_zero_of_le hle, ENNReal.toReal_zero, zero_add,
      ENNReal.toReal_sub_of_le hle hb, abs_sub_comm, abs_of_nonneg (by linarith)]
  · have hr := ENNReal.toReal_mono ha hle
    rw [tsub_eq_zero_of_le hle, ENNReal.toReal_zero, add_zero,
      ENNReal.toReal_sub_of_le hle ha, abs_of_nonneg (by linarith)]

/-- The means of a function bounded by one differ by at most twice the total variation. -/
theorem abs_integral_sub_le_tv (H : Ω → ℝ) (hH : Measurable H) (h1 : ∀ ω, abs (H ω) ≤ 1) :
    abs ((∫ ω, H ω ∂μ) - ∫ ω, H ω ∂ν) ≤ 2 * (Bg.tv μ ν).toReal := by
  have hf0 : ∀ ω, 0 ≤ H ω + 1 := fun ω => by linarith [(abs_le.mp (h1 ω)).1]
  have hf2 : ∀ ω, H ω + 1 ≤ 2 := fun ω => by linarith [(abs_le.mp (h1 ω)).2]
  have hint : ∀ (ρ : Measure Ω) [IsProbabilityMeasure ρ], Integrable H ρ := fun ρ _ =>
    Integrable.of_bound hH.aestronglyMeasurable 1
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact h1 ω)
  have hlayer : ∀ (ρ : Measure Ω) [IsProbabilityMeasure ρ],
      (∫ ω, H ω ∂ρ) + 1 = ∫ t in Set.Ioc (0 : ℝ) 2, ρ.real {a | t ≤ H a + 1} := by
    intro ρ _
    have h := Integrable.integral_eq_integral_Ioc_meas_le (μ := ρ) (f := fun ω => H ω + 1)
      (M := 2) ((hint ρ).add (integrable_const 1)) (ae_of_all _ hf0) (ae_of_all _ hf2)
    rw [integral_add (hint ρ) (integrable_const 1), integral_const] at h
    simpa using h
  have hlint : ∀ (ρ : Measure Ω) [IsProbabilityMeasure ρ],
      IntegrableOn (fun t : ℝ => ρ.real {a | t ≤ H a + 1}) (Set.Ioc 0 2) := by
    intro ρ _
    have hanti : Antitone fun t : ℝ => ρ.real {a | t ≤ H a + 1} := fun s t hst =>
      measureReal_mono fun a (ha : t ≤ H a + 1) => hst.trans ha
    refine Integrable.of_bound hanti.measurable.aestronglyMeasurable 1 (ae_of_all _ fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  have hsub : (∫ ω, H ω ∂μ) - ∫ ω, H ω ∂ν =
      ∫ t in Set.Ioc (0 : ℝ) 2, (μ.real {a | t ≤ H a + 1} - ν.real {a | t ≤ H a + 1}) := by
    rw [integral_sub (hlint μ) (hlint ν), ← hlayer μ, ← hlayer ν]
    ring
  have h := norm_setIntegral_le_of_norm_le_const (μ := (volume : Measure ℝ)) (s := Set.Ioc 0 2)
    (f := fun t => μ.real {a | t ≤ H a + 1} - ν.real {a | t ≤ H a + 1})
    (C := (Bg.tv μ ν).toReal) (by simp) fun t _ => by
      rw [Real.norm_eq_abs]
      exact abs_real_sub_le_tv μ ν
        (measurableSet_le measurable_const (hH.add_const 1))
  rw [Real.norm_eq_abs, ← hsub] at h
  refine h.trans (le_of_eq ?_)
  rw [Real.volume_real_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 2)]
  ring

end SigmaModel.CalReverseMGF
