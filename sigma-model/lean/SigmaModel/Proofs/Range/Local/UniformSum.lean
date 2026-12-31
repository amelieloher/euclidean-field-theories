module

public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The filter of Step 1 (P2:L6504–L6509)

`uniformTime L k` is the law of `|U₁ + … + U_k|` for independent uniform variables on `[-L, L]`. Its
cosine transform is `(sin(Lw)/(Lw))^k`, and its hyperbolic transform is `(sinh(La)/(La))^k`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace SigmaModel.RangeLocal

/-- The uniform law on `[-L, L]`. -/
noncomputable def uniformLaw (L : ℝ) : Measure ℝ :=
  (ENNReal.ofReal (2 * L))⁻¹ • volume.restrict (Ioc (-L) L)

theorem uniformLaw_probability {L : ℝ} (hL : 0 < L) : IsProbabilityMeasure (uniformLaw L) := by
  constructor
  have h : ENNReal.ofReal (2 * L) ≠ 0 := by simpa using hL
  simp only [uniformLaw, Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Ioc, smul_eq_mul]
  rw [show L - -L = 2 * L by ring, ENNReal.inv_mul_cancel h ENNReal.ofReal_ne_top]

theorem integral_uniformLaw {L : ℝ} (hL : 0 < L) (f : ℝ → ℂ) :
    ∫ x, f x ∂uniformLaw L = ((2 * L : ℝ) : ℂ)⁻¹ * ∫ x in (-L)..L, f x := by
  rw [uniformLaw, integral_smul_measure, intervalIntegral.integral_of_le (by linarith),
    ENNReal.toReal_inv, ENNReal.toReal_ofReal (by positivity), Complex.real_smul]
  push_cast
  rfl

theorem uniform_cos {L : ℝ} (hL : 0 < L) (w : ℝ) :
    ∫ x, Complex.exp ((w * x : ℝ) * Complex.I) ∂uniformLaw L = (Real.sinc (L * w) : ℂ) := by
  rw [integral_uniformLaw hL]
  by_cases hw : w = 0
  · subst hw
    have : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
    simp
    field_simp
    norm_num
  · have hc : (w : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast hw) Complex.I_ne_zero
    have he : (fun x : ℝ => Complex.exp ((w * x : ℝ) * Complex.I)) =
        fun x : ℝ => Complex.exp ((w : ℂ) * Complex.I * x) := by
      funext x; push_cast; ring_nf
    rw [he, integral_exp_mul_complex hc, Real.sinc_of_ne_zero (mul_ne_zero hL.ne' hw)]
    have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
    have hw' : (w : ℂ) ≠ 0 := by exact_mod_cast hw
    have h1 : (w : ℂ) * Complex.I * (L : ℝ) = ((L * w : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have h2 : (w : ℂ) * Complex.I * ((-L : ℝ) : ℂ) = -((L * w : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [h1, h2, Complex.ofReal_div, Complex.ofReal_sin, Complex.sin]
    push_cast
    field_simp
    rw [Complex.I_sq]
    ring

theorem uniform_cosh {L : ℝ} (hL : 0 < L) {a : ℝ} (ha : a ≠ 0) :
    ∫ x, Real.exp (a * x) ∂uniformLaw L = Real.sinh (L * a) / (L * a) := by
  rw [uniformLaw, integral_smul_measure, ← intervalIntegral.integral_of_le (by linarith),
    ENNReal.toReal_inv, ENNReal.toReal_ofReal (by positivity),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => Real.exp (a * x) / a) (fun x _ => ?_)
      (Continuous.intervalIntegrable (by fun_prop) _ _), Real.sinh_eq]
  · simp only [smul_eq_mul, mul_comm a, neg_mul]
    field_simp
  · refine (((hasDerivAt_id x).const_mul a).exp.div_const a).congr_deriv ?_
    simp only [id]
    field_simp

/-- The law of `|U₁ + … + U_k|`. -/
noncomputable def uniformTime (L : ℝ) (k : ℕ) : Measure ℝ :=
  (Measure.pi fun _ : Fin k => uniformLaw L).map fun x => |∑ j, x j|

variable {L : ℝ} (k : ℕ)

theorem uniformTime_probability (hL : 0 < L) : IsProbabilityMeasure (uniformTime L k) := by
  have := uniformLaw_probability hL
  exact (Measure.isProbabilityMeasure_map_iff (Continuous.aemeasurable (by fun_prop))).2 inferInstance

theorem uniformTime_ae (hL : 0 < L) : ∀ᵐ s ∂uniformTime L k, s ∈ Icc (0 : ℝ) (k * L) := by
  have := uniformLaw_probability hL
  refine (ae_map_iff (by fun_prop) measurableSet_Icc).2 ?_
  have h1 : ∀ᵐ x ∂uniformLaw L, |x| ≤ L := by
    refine (Measure.smul_absolutelyContinuous).ae_le ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact abs_le.2 ⟨hx.1.le, hx.2⟩
  have h2 : ∀ᵐ x ∂(Measure.pi fun _ : Fin k => uniformLaw L), ∀ j, |x j| ≤ L :=
    ae_all_iff.2 fun j => (measurePreserving_eval (fun _ : Fin k => uniformLaw L) j).quasiMeasurePreserving.ae h1
  filter_upwards [h2] with x hx
  refine ⟨abs_nonneg _, (Finset.abs_sum_le_sum_abs _ _).trans ?_⟩
  simpa using Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hx j

theorem uniformTime_cos (hL : 0 < L) (w : ℝ) :
    ∫ s, Real.cos (s * w) ∂uniformTime L k = Real.sinc (L * w) ^ k := by
  have := uniformLaw_probability hL
  have hp : ∫ x, Complex.exp ((w * ∑ j, x j : ℝ) * Complex.I) ∂(Measure.pi fun _ : Fin k => uniformLaw L) =
      ((Real.sinc (L * w) ^ k : ℝ) : ℂ) := by
    have he : (fun x : Fin k → ℝ => Complex.exp ((w * ∑ j, x j : ℝ) * Complex.I)) =
        fun x => ∏ j, Complex.exp ((w * x j : ℝ) * Complex.I) := by
      funext x
      rw [← Complex.exp_sum]
      push_cast
      rw [Finset.mul_sum, Finset.sum_mul]
    rw [he, integral_fintype_prod_eq_prod (fun _ (x : ℝ) => Complex.exp ((w * x : ℝ) * Complex.I))]
    simp only [uniform_cos hL, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Complex.ofReal_pow]
  rw [uniformTime, integral_map (by fun_prop) (by fun_prop)]
  have hr := congrArg Complex.re hp
  rw [Complex.ofReal_re, ← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm] at hr
  · rw [← hr]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [Complex.reCLM_apply, Complex.exp_ofReal_mul_I_re]
    rcases abs_cases (∑ j, x j) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
    · ring_nf
    · rw [neg_mul, Real.cos_neg]; ring_nf
  · refine Integrable.of_bound (by fun_prop) 1 (.of_forall fun x => ?_)
    rw [Complex.norm_exp_ofReal_mul_I]

private theorem integrable_exp_sum (hL : 0 < L) (a : ℝ) :
    Integrable (fun x : Fin k → ℝ => Real.exp (a * ∑ j, x j)) (Measure.pi fun _ : Fin k => uniformLaw L) := by
  have := uniformLaw_probability hL
  have he : (fun x : Fin k → ℝ => Real.exp (a * ∑ j, x j)) = fun x => ∏ j, Real.exp (a * x j) := by
    funext x
    rw [← Real.exp_sum, Finset.mul_sum]
  rw [he]
  refine Integrable.fintype_prod (f := fun _ (x : ℝ) => Real.exp (a * x)) fun _ => ?_
  refine Integrable.smul_measure ?_ (by simpa using hL)
  exact (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioc_subset_Icc_self

theorem uniformTime_cosh (hL : 0 < L) {a : ℝ} (ha : a ≠ 0) :
    ∫ s, Real.cosh (a * s) ∂uniformTime L k = (Real.sinh (L * a) / (L * a)) ^ k := by
  have := uniformLaw_probability hL
  have hp (a : ℝ) (ha : a ≠ 0) :
      ∫ x, Real.exp (a * ∑ j, x j) ∂(Measure.pi fun _ : Fin k => uniformLaw L) =
      (Real.sinh (L * a) / (L * a)) ^ k := by
    have he : (fun x : Fin k → ℝ => Real.exp (a * ∑ j, x j)) = fun x => ∏ j, Real.exp (a * x j) := by
      funext x
      rw [← Real.exp_sum, Finset.mul_sum]
    rw [he, integral_fintype_prod_eq_prod (fun _ (x : ℝ) => Real.exp (a * x))]
    simp only [uniform_cosh hL ha, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [uniformTime, integral_map (by fun_prop) (by fun_prop)]
  have he : (fun x : Fin k → ℝ => Real.cosh (a * |∑ j, x j|)) =
      fun x => (Real.exp (a * ∑ j, x j) + Real.exp (-a * ∑ j, x j)) / 2 := by
    funext x
    have : Real.cosh (a * |∑ j, x j|) = Real.cosh (a * ∑ j, x j) := by
      rcases abs_cases (∑ j, x j) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
      rw [mul_neg, Real.cosh_neg]
    rw [this, Real.cosh_eq, neg_mul]
  rw [he, integral_div, integral_add (integrable_exp_sum k hL a) (integrable_exp_sum k hL (-a)), hp a ha,
    hp (-a) (neg_ne_zero.2 ha)]
  rw [mul_neg, Real.sinh_neg, neg_div_neg_eq]
  ring

/-- The numerator factor of L6508: `|sin y / y| ≤ 4/5` for `y² ≥ 2`. -/
theorem abs_sinc_le {y : ℝ} (hy : 2 ≤ y ^ 2) : |Real.sinc y| ≤ 4 / 5 := by
  have h0 : y ≠ 0 := by rintro rfl; norm_num at hy
  rw [Real.sinc_of_ne_zero h0, abs_div]
  have h1 : (5 / 4 : ℝ) ≤ |y| := by
    refine le_of_sq_le_sq ?_ (abs_nonneg y)
    rw [sq_abs]; linarith
  rw [div_le_iff₀ (by linarith)]
  linarith [Real.abs_sin_le_one y]

/-- The denominator factor of L6508: `sinh y / y ≥ 5/4` for `y ≥ 0`, `y² ≥ 2`. -/
theorem le_sinhc {y : ℝ} (hy0 : 0 ≤ y) (hy : 2 ≤ y ^ 2) : 5 / 4 ≤ Real.sinh y / y := by
  have h0 : 0 < y := lt_of_le_of_ne hy0 (by rintro rfl; norm_num at hy)
  rw [le_div_iff₀ h0]
  have h1 : Real.sinh y = 2 * Real.sinh (y / 2) * Real.cosh (y / 2) := by
    rw [← Real.sinh_two_mul]; ring_nf
  have h2 : y / 2 ≤ Real.sinh (y / 2) := Real.self_le_sinh_iff.2 (by linarith)
  have h3 : Real.cosh (y / 2) = 1 + 2 * Real.sinh (y / 4) ^ 2 := by
    have := Real.cosh_two_mul (y / 4)
    rw [show 2 * (y / 4) = y / 2 by ring, Real.cosh_sq] at this
    linarith
  have h4 : y / 4 ≤ Real.sinh (y / 4) := Real.self_le_sinh_iff.2 (by linarith)
  have h5 : (5 / 4 : ℝ) ≤ Real.cosh (y / 2) := by
    rw [h3]; nlinarith [mul_self_le_mul_self (by linarith) h4]
  rw [h1]
  nlinarith [mul_le_mul h2 h5 (by norm_num) (by linarith [Real.sinh_nonneg_iff.2 (by linarith : 0 ≤ y / 2)])]

end SigmaModel.RangeLocal
