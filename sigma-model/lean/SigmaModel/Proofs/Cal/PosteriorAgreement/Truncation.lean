module

public import SigmaModel.Defs.Euclid.Basic

/-!
# Truncating a test of fourth norm at most one
P2:L4707: the part of a test above the level `M` contributes at most `1/M³`. No hypothesis on the
model.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel.CalPosteriorAgreement

/-- The test cut at the level `M` and rescaled to be bounded by one. -/
@[expose] noncomputable def cutTest {α : Type*} (M : ℝ) (f : α → ℝ) (x : α) : ℝ :=
  max (-M) (min M (f x)) / M

theorem abs_cutTest_le {α : Type*} {M : ℝ} (hM : 0 < M) (f : α → ℝ) (x : α) :
    |cutTest M f x| ≤ 1 := by
  rw [cutTest, abs_div, abs_of_pos hM, div_le_one hM, abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

theorem measurable_cutTest {α : Type*} [MeasurableSpace α] (M : ℝ) {f : α → ℝ}
    (hf : Measurable f) : Measurable (cutTest M f) := by
  unfold cutTest
  fun_prop

private theorem abs_sub_cut_le {M : ℝ} (hM : 0 < M) (x : ℝ) :
    |x - max (-M) (min M x)| ≤ ‖x‖^(4 : ℝ) / M^3 := by
  have h4 : ‖x‖^(4 : ℝ) = |x|^4 := by
    rw [Real.norm_eq_abs, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [h4]
  by_cases h : |x| ≤ M
  · obtain ⟨h1, h2⟩ := abs_le.mp h
    rw [min_eq_right h2, max_eq_right h1, sub_self, abs_zero]
    positivity
  · have h' : M < |x| := lt_of_not_ge h
    have h1 : |x - max (-M) (min M x)| ≤ |x| := by
      rcases le_total 0 x with hx | hx
      · rw [abs_of_nonneg hx] at h' ⊢
        rw [min_eq_left h'.le, max_eq_right (by linarith), abs_of_nonneg (by linarith)]
        linarith
      · rw [abs_of_nonpos hx] at h' ⊢
        rw [min_eq_right (by linarith), max_eq_left (by linarith), abs_of_nonpos (by linarith)]
        linarith
    refine h1.trans ?_
    rw [le_div_iff₀ (by positivity), pow_succ' |x| 3]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hM.le h'.le 3) (abs_nonneg x)

theorem abs_integral_sub_cut_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf : Measurable f) (h4 : MemLp f 4 μ)
    (hn : euclidLp μ 4 f ≤ 1) {M : ℝ} (hM : 0 < M) :
    |(∫ x, f x ∂μ) - M * ∫ x, cutTest M f x ∂μ| ≤ 1 / M^3 := by
  have hint : Integrable f μ := h4.integrable (by norm_num)
  have hcut : Integrable (cutTest M f) μ :=
    Integrable.of_bound (measurable_cutTest M hf).aestronglyMeasurable 1
      (ae_of_all _ fun x => abs_cutTest_le hM f x)
  have hpow : Integrable (fun x => ‖f x‖^(4 : ℝ)) μ := by
    simpa using h4.integrable_norm_rpow (by norm_num) (by norm_num)
  have hmom : ∫ x, ‖f x‖^(4 : ℝ) ∂μ ≤ 1 := by
    have h := h4.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)
    have h0 : 0 ≤ ∫ x, ‖f x‖^(4 : ℝ) ∂μ := integral_nonneg fun x => by positivity
    unfold euclidLp at hn
    rw [show ((4 : ℝ≥0) : ℝ≥0∞) = 4 by norm_num, h,
      ENNReal.toReal_ofReal (by positivity)] at hn
    have h4' : (4 : ℝ≥0∞).toReal = 4 := by norm_num
    rw [h4'] at hn
    have := Real.rpow_le_rpow (by positivity) hn (show (0 : ℝ) ≤ 4 by norm_num)
    rwa [Real.one_rpow, Real.rpow_inv_rpow h0 (by norm_num)] at this
  rw [← integral_const_mul, ← integral_sub hint (hcut.const_mul M), ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hpow.div_const (M^3)) (ae_of_all _ fun x => ?_)).trans ?_
  · have e : M * cutTest M f x = max (-M) (min M (f x)) := by
      rw [cutTest]
      field_simp
    rw [e, Real.norm_eq_abs]
    exact abs_sub_cut_le hM (f x)
  · rw [integral_div]
    exact div_le_div_of_nonneg_right hmom (by positivity)

end SigmaModel.CalPosteriorAgreement
