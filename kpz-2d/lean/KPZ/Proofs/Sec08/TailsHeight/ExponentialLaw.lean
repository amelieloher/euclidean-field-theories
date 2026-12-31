module

public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import KPZ.Proofs.Sec08.TailsHeight.Distribution
import KPZ.Proofs.Sec08.TailsHeight.Deviation
import KPZ.Proofs.Sec08.TailsHeight.ExpMoment

/-!
# Moment and support bounds for the mean-one exponential

These bounds are the exponential-coordinate inputs to Step 4 of the proof of Lemma 8.2.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.TailsHeight

/-- The exponential coordinate is nonnegative almost surely. -/
public theorem expMeasure_one_ae_nonneg : ∀ᵐ x ∂expMeasure 1, (0 : ℝ) ≤ x := by
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have he := cdf_expMeasure_eq (r := 1) one_pos 0
  rw [cdf_eq_real, measureReal_def, ite_eq_left le_rfl, mul_zero, neg_zero, Real.exp_zero, sub_self] at he
  apply ae_iff.mpr
  have hzero : (expMeasure 1) (Iic 0) = 0 :=
    ((ENNReal.toReal_eq_zero_iff _).mp he).resolve_right (measure_ne_top _ _)
  exact measure_mono_null (fun x hx => (lt_of_not_ge hx).le) hzero

private theorem abs_expMeasure_tail (u : ℝ) (hu : 0 ≤ u) :
    (expMeasure 1) {x | u < |x|} ≤ ENNReal.ofReal (Real.exp (-1 * u)) := by
  have he : {x : ℝ | u < |x|} =ᵐ[expMeasure 1] Ioi u := by
    filter_upwards [expMeasure_one_ae_nonneg] with x hx
    change (u < |x|) = (u < x)
    rw [abs_of_nonneg hx]
  rw [measure_congr he]
  exact (measure_mono Ioi_subset_Ici_self).trans (by
    rw [expMeasure_one_tail, neg_one_mul, min_eq_right (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu))])

/-- An exponential moment of the exponential coordinate, from its survival function. -/
public theorem expMeasure_one_exp_half :
    (∫⁻ x, ENNReal.ofReal (Real.exp (1 / 2 * |x|)) ∂expMeasure 1) ≤ 2 := by
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have h := lintegral_exp_le_of_tail (P := expMeasure 1) (Y := fun x => |x|)
    continuous_abs.measurable (fun _ => abs_nonneg _) zero_le_one (r := 1 / 2) (k := 1)
    (by norm_num) (by norm_num) (fun u hu => by simpa only [one_mul] using abs_expMeasure_tail u hu)
  norm_num at h
  exact h

/-- Square integrability and a universal bound on the second moment. -/
public theorem expMeasure_one_second_moment :
    MemLp (id : ℝ → ℝ) 2 (expMeasure 1) ∧ (∫ x, x ^ 2 ∂expMeasure 1) ≤ 16 := by
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have h := second_moment_of_exponential_tail (P := expMeasure 1) (Y := fun x => |x|)
    continuous_abs.measurable (fun _ => abs_nonneg _) (k := 1) one_pos abs_expMeasure_tail
  refine ⟨?_, ?_⟩
  · apply (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr
    simpa only [sq_abs, id_eq] using h.1.integrable_sq
  · simpa only [sq_abs, one_pow, div_one] using h.2

/-- At least half the exponential probability lies in `[0,1]`. -/
public theorem expMeasure_one_Icc :
    (1 / 2 : ℝ≥0∞) ≤ (expMeasure 1) (Icc 0 1) := by
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have he : Icc (0 : ℝ) 1 =ᵐ[expMeasure 1] Iic 1 := by
    filter_upwards [expMeasure_one_ae_nonneg] with x hx
    simp only [mem_Icc, hx, true_and, mem_Iic]
  rw [measure_congr he, ← ofReal_cdf, cdf_expMeasure_eq one_pos,
    ite_eq_left (by norm_num : (0 : ℝ) ≤ 1), one_mul, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
  apply ENNReal.ofReal_le_ofReal
  have he' : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith only [Real.add_one_le_exp (1 : ℝ)]
  linarith only [he']

end KPZ.TailsHeight
