module

public import SigmaModel.Proofs.Loc.LogDet.Strip
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Bounds for the small transverse momenta and the logarithmic correction (L3147). -/

public section

open Real Set

namespace SigmaModel.LocLogDetStrip

private theorem arsinh_bounds {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    z / 2 ≤ arsinh z ∧ arsinh z ≤ z ∧ z - arsinh z ≤ z ^ 3 := by
  rcases hz.1.eq_or_lt with h | h
  · simp [← h]
  obtain ⟨c, hc, he⟩ := exists_deriv_eq_slope (f := arsinh) h continuous_arsinh.continuousOn
    differentiable_arsinh.differentiableOn
  rw [(hasDerivAt_arsinh c).deriv, arsinh_zero, sub_zero, sub_zero] at he
  let d := √(1 + c ^ 2)
  have hd : 0 < d := by dsimp [d]; positivity
  have hd₁ : 1 ≤ d := one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg c))
  have hd₂ : d ≤ 1 + c ^ 2 := (sqrt_le_left (by positivity)).2
    (by nlinarith only [sq_nonneg c, sq_nonneg (c ^ 2)])
  have hc₂ : c ^ 2 ≤ z ^ 2 := pow_le_pow_left₀ hc.1.le hc.2.le 2
  have hd₃ : d ≤ 2 := by
    have hz₂ : z ^ 2 ≤ 1 := by
      simpa using pow_le_pow_left₀ hz.1 hz.2 2
    linarith
  have hval : arsinh z = z / d := by
    change d⁻¹ = arsinh z / z at he
    rw [inv_eq_one_div, div_eq_div_iff hd.ne' h.ne'] at he
    apply (eq_div_iff hd.ne').2
    linarith
  have hu : arsinh z ≤ z := by
    rw [hval, div_le_iff₀ hd]
    nlinarith only [mul_nonneg hz.1 (sub_nonneg.mpr hd₁)]
  have hnonneg := arsinh_nonneg_iff.mpr hz.1
  refine ⟨?_, hu, ?_⟩
  · rw [hval]
    exact div_le_div_of_nonneg_left h.le hd hd₃
  · have hzval : z = arsinh z * d := by rw [hval, div_mul_cancel₀ _ hd.ne']
    calc
      z - arsinh z = arsinh z * (d - 1) := by linarith
      _ ≤ z * (z ^ 2) := by gcongr; linarith
      _ = _ := by ring

theorem rate_bounds {s : ℝ} (h : s ∈ Icc (0 : ℝ) (1 / 2)) :
    2 * s ≤ rate s ∧ rate s ≤ 2 * π * s ∧
      2 * π * s - rate s ≤ 3 * π ^ 3 * s ^ 3 := by
  have h₀ : 0 ≤ π * s := mul_nonneg pi_pos.le h.1
  have h₁ : π * s ≤ π / 2 := by nlinarith [mul_le_mul_of_nonneg_left h.2 pi_pos.le]
  have hsinl := mul_le_sin h₀ h₁
  have hs : 2 * s ≤ sin (π * s) := by
    convert hsinl using 1
    field_simp
  have hsn : 0 ≤ sin (π * s) := (mul_nonneg (by norm_num) h.1).trans hs
  have hsu := sin_le h₀
  obtain ⟨hl, hu, he⟩ := arsinh_bounds ⟨hsn, sin_le_one _⟩
  have hcube : sin (π * s) ^ 3 ≤ (π * s) ^ 3 := pow_le_pow_left₀ hsn hsu 3
  rw [mul_pow] at hcube
  have hsin := sin_ge_sub_cube h₀
  rw [mul_pow] at hsin
  refine ⟨?_, ?_, ?_⟩ <;> unfold rate <;>
    linarith [mul_nonneg (pow_nonneg pi_pos.le 3) (pow_nonneg h.1 3)]

private theorem exp_neg_lt_one {a : ℝ} (ha : 0 < a) : exp (-a) < 1 :=
  exp_lt_one_iff.mpr (neg_neg_of_pos ha)

theorem correction_abs_le {c b : ℝ} (hc : 0 < c) (hb : c ≤ b) :
    |correction b| ≤ exp (-c) / (1 - exp (-c)) := by
  have hp := sub_pos.mpr (exp_neg_lt_one (hc.trans_le hb))
  have hq := exp_le_exp.mpr (neg_le_neg hb)
  rw [correction, abs_of_nonpos (log_nonpos hp.le (by linarith [exp_pos (-b)])), ← log_inv]
  calc
    log (1 - exp (-b))⁻¹ ≤ (1 - exp (-b))⁻¹ - 1 := log_le_sub_one_of_pos (inv_pos.mpr hp)
    _ = exp (-b) / (1 - exp (-b)) := by field_simp; ring
    _ ≤ exp (-c) / (1 - exp (-c)) :=
      div_le_div₀ (exp_pos _).le hq (sub_pos.mpr (exp_neg_lt_one hc)) (sub_le_sub_left hq _)

theorem correction_sub_le {a b c : ℝ} (hc : 0 < c) (ha : c ≤ a) (hab : a ≤ b) :
    |correction a - correction b| ≤ exp (-c) / (1 - exp (-c)) * (b - a) := by
  have hpa := sub_pos.mpr (exp_neg_lt_one (hc.trans_le ha))
  have hpb := sub_pos.mpr (exp_neg_lt_one ((hc.trans_le ha).trans_le hab))
  have hab' := exp_le_exp.mpr (neg_le_neg hab)
  have he := exp_le_exp.mpr (neg_le_neg ha)
  have hinc := log_le_log hpa (sub_le_sub_left hab' _)
  unfold correction
  rw [abs_of_nonpos (sub_nonpos.mpr hinc), neg_sub,
    ← log_div hpb.ne' hpa.ne']
  calc
    _ ≤ (1 - exp (-b)) / (1 - exp (-a)) - 1 := log_le_sub_one_of_pos (div_pos hpb hpa)
    _ = (exp (-a) - exp (-b)) / (1 - exp (-a)) := by field_simp; ring
    _ ≤ (exp (-a) * (b - a)) / (1 - exp (-a)) := by
      apply div_le_div_of_nonneg_right _ hpa.le
      have h1 := Real.add_one_le_exp (a - b)
      have h2 : exp (-b) = exp (-a) * exp (a - b) := by rw [← exp_add]; congr 1; ring
      rw [h2]
      nlinarith only [mul_le_mul_of_nonneg_left h1 (exp_pos (-a)).le]
    _ = (exp (-a) / (1 - exp (-a))) * (b - a) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (div_le_div₀ (exp_pos _).le he (sub_pos.mpr (exp_neg_lt_one hc)) (sub_le_sub_left he _))
      (sub_nonneg.mpr hab)

end SigmaModel.LocLogDetStrip