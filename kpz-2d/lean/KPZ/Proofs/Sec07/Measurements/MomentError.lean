module

public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.Probability.Moments.Variance

/-! The second-moment estimates used for the first variation in Step 1 of the proof of Proposition
7.5. -/

open MeasureTheory ProbabilityTheory

namespace KPZ.Measurements

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

public theorem lpNorm_two_real {f : Ω → ℝ} (hf : MemLp f 2 P) :
    lpNorm f 2 P = Real.sqrt (∫ x, f x ^ 2 ∂P) := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hf.aestronglyMeasurable,
    Real.sqrt_eq_rpow]
  norm_num [Real.norm_eq_abs, Real.rpow_ofNat, sq_abs, one_div]

private theorem abs_integral_mul {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    |∫ x, f x * g x ∂P| ≤ lpNorm f 2 P * lpNorm g 2 P := by
  have he := integral_mul_norm_le_Lp_mul_Lq (μ := P) Real.HolderConjugate.two_two
    (by simpa only [ENNReal.ofReal_ofNat] using hf) (by simpa only [ENNReal.ofReal_ofNat] using hg)
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [norm_mul]
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hf.aestronglyMeasurable,
    lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hg.aestronglyMeasurable]
  simpa only [ENNReal.toReal_ofNat, one_div] using he

public theorem product_error {f g f' g' : Ω → ℝ}
    (hf : MemLp f 2 P) (hg : MemLp g 2 P) (hf' : MemLp f' 2 P) (hg' : MemLp g' 2 P) :
    |(∫ x, f x * g x ∂P) - ∫ x, f' x * g' x ∂P| ≤
      lpNorm (f - f') 2 P * lpNorm g 2 P + lpNorm f' 2 P * lpNorm (g - g') 2 P := by
  have h (x : Ω) : f x * g x - f' x * g' x =
      (f - f') x * g x + f' x * (g - g') x := by simp only [Pi.sub_apply]; ring
  have hi : Integrable (fun x => f x * g x) P := hf.integrable_mul hg
  have hi' : Integrable (fun x => f' x * g' x) P := hf'.integrable_mul hg'
  rw [← integral_sub hi hi']
  simp_rw [h]
  have h₁ : Integrable (fun x => (f - f') x * g x) P := (hf.sub hf').integrable_mul hg
  have h₂ : Integrable (fun x => f' x * (g - g') x) P := hf'.integrable_mul (hg.sub hg')
  rw [integral_add h₁ h₂]
  exact (abs_add_le _ _).trans (add_le_add (abs_integral_mul (hf.sub hf') hg)
    (abs_integral_mul hf' (hg.sub hg')))

public theorem variance_error [IsProbabilityMeasure P] {f g : Ω → ℝ}
    (hf : MemLp f 2 P) (hg : MemLp g 2 P) (hm : ∫ x, g x ∂P = 0) :
    |variance f P - variance g P| ≤ lpNorm (f - g) 2 P * (lpNorm f 2 P + lpNorm g 2 P) +
      (lpNorm (f - g) 2 P)^2 := by
  have hp := product_error hf hf hg hg
  have h : |∫ x, f x ∂P| ≤ lpNorm (f - g) 2 P := by
    have H := abs_integral_mul (hf.sub hg) (memLp_const (1 : ℝ))
    simp only [Pi.sub_apply, mul_one] at H
    rw [integral_sub (hf.integrable (by norm_num)) (hg.integrable (by norm_num)), hm, sub_zero] at H
    simpa [lpNorm_const (by norm_num : (2 : ENNReal) ≠ 0) (NeZero.ne P)] using H
  rw [variance_eq_sub hf, variance_eq_sub hg, hm, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero]
  have he : (∫ x, f x ^ 2 ∂P) - (∫ x, f x ∂P) ^ 2 - (∫ x, g x ^ 2 ∂P) =
      ((∫ x, f x * f x ∂P) - (∫ x, g x * g x ∂P)) - (∫ x, f x ∂P) ^ 2 := by
    simp only [pow_two]
    ring
  simp only [Pi.pow_apply]
  rw [he]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (sq_nonneg (∫ x, f x ∂P))]
  have hs := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at hs
  nlinarith only [hp, hs]

end KPZ.Measurements
