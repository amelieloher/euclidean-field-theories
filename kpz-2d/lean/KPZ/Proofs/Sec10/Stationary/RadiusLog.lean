module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! A logarithmic bound uniform in the parameters, and a bounded-ratio
comparison for the short-time smoothing scale in Proposition 10.4. -/

noncomputable section

namespace KPZ.StationaryProof

public theorem radius_log_uniform {A : ℝ → ℝ} {G δ : ℝ} (hA : ∀ t, 1 ≤ A t)
    (hG : 1 ≤ G) (hδ : 0 < δ)
    (hg : ∀ t, 2 ≤ t → G⁻¹ * (t / 2) ^ δ ≤ A t / A 2)
    {t : ℝ} (ht : 2 ≤ t) :
    Real.log (Real.sqrt (t * A t)) ≤ (G / δ + 2) * A t := by
  have ht₀ : 0 < t := by linarith
  have hG₀ := zero_lt_one.trans_le hG
  have hA₀ := zero_lt_one.trans_le (hA t)
  have he := (hg t ht).trans (div_le_self hA₀.le (hA 2))
  rw [← div_eq_inv_mul, div_le_iff₀ hG₀] at he
  rw [mul_comm (A t) G] at he
  have hlog := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (by positivity : 0 < t / 2) δ)
  rw [Real.log_rpow (by positivity)] at hlog
  have hlogT : Real.log t = Real.log (t / 2) + Real.log 2 := by
    rw [Real.log_div ht₀.ne' (by norm_num : (2 : ℝ) ≠ 0), sub_add_cancel]
  have hlog2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  have hlogA := Real.log_le_sub_one_of_pos hA₀
  have hdiv : Real.log (t / 2) ≤ (G / δ) * A t := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
    linarith only [hlog, he]
  rw [Real.log_sqrt (mul_nonneg ht₀.le hA₀.le), Real.log_mul ht₀.ne' hA₀.ne', hlogT]
  nlinarith only [hdiv, hlog2, hlogA, hA t, mul_nonneg (div_nonneg hG₀.le hδ.le) hA₀.le]

public theorem short_radius_uniform {A : ℝ → ℝ} {G S T : ℝ} (hG : 1 ≤ G)
    (hA : ∀ t, 1 ≤ A t) (hS : 2 ≤ S) (hst : S ≤ T) (hT : T ≤ 2 * S)
    (hg : A T / A S ≤ G * Real.sqrt (T / S)) :
    A T ≤ 2 * G * A S ∧ Real.sqrt (T * A T) ≤ 2 * G * Real.sqrt (S * A S) := by
  have hS₀ : 0 < S := by linarith
  have hT₀ := hS₀.trans_le hst
  have hG₀ := zero_lt_one.trans_le hG
  have hAS := zero_lt_one.trans_le (hA S)
  have hAT := zero_lt_one.trans_le (hA T)
  have hsq : Real.sqrt (T / S) ≤ 2 := by
    apply (Real.sqrt_le_iff).2
    exact ⟨by norm_num, (div_le_iff₀ hS₀).2 (by linarith only [hT, hS₀])⟩
  have ha : A T ≤ 2 * G * A S := (div_le_iff₀ hAS).1
    (hg.trans (by rw [mul_comm 2]; exact mul_le_mul_of_nonneg_left hsq hG₀.le))
  refine ⟨ha, ?_⟩
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).1
  rw [mul_pow, Real.sq_sqrt (mul_nonneg hT₀.le hAT.le), Real.sq_sqrt (mul_nonneg hS₀.le hAS.le)]
  have hG2 : G ≤ G ^ 2 := by nlinarith only [mul_le_mul_of_nonneg_right hG hG₀.le]
  calc
    _ ≤ (2 * S) * (2 * G * A S) := mul_le_mul hT ha hAT.le (by positivity)
    _ = (4 * G) * (S * A S) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith only [hG2]) (mul_nonneg hS₀.le hAS.le)

end KPZ.StationaryProof
