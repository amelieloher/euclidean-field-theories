module

public import Phi44Eps.Statements.Foundations.FndA.HeatKernel
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# The heat kernel of `ℤ` on a shifted contour

* `heatSymbol t z = e^{-2t(1-cos z)}`, an entire function of period `2π`.
* `lineHeatKernel_shift`: `2π p_t(n) = ∫_{-π}^{π} e^{in(θ+iτ)} e^{-2t(1-cos(θ+iτ))} dθ` for every real `τ`.
* `quartic_mul_gaussian_le`, `integral_gaussian_rest`: a fourth power of `√t |θ|` is absorbed by half of the exponent `4tθ²/π²`.
* `cosh_shift_le`: `2t(cosh τ - 1)` is bounded for `tτ² = a²`, `t ≥ 1`.
-/

public section

open MeasureTheory Complex

namespace Phi44Eps.Proofs.HeatShape

/-- The symbol `e^{-2t(1-cos z)}` of the heat semigroup of `ℤ`, for complex `z`. -/
@[expose] noncomputable def heatSymbol (t : ℝ) (z : ℂ) : ℂ := cexp (-(2 * (t : ℂ) * (1 - Complex.cos z)))

theorem differentiable_heatSymbol (t : ℝ) : Differentiable ℂ (heatSymbol t) := by
  unfold heatSymbol; fun_prop

private theorem integral_sin_symbol (t : ℝ) (n : ℤ) :
    ∫ θ in (-Real.pi)..Real.pi, Real.exp (-(2 * t * (1 - Real.cos θ))) * Real.sin (n * θ) = 0 := by
  have h := intervalIntegral.integral_comp_neg (a := -Real.pi) (b := Real.pi)
    (fun θ => Real.exp (-(2 * t * (1 - Real.cos θ))) * Real.sin (n * θ))
  simp only [Real.cos_neg, mul_neg, Real.sin_neg, intervalIntegral.integral_neg, neg_neg] at h
  linarith

private theorem lineHeatKernel_real_contour (t : ℝ) (n : ℤ) :
    2 * (Real.pi : ℂ) * ((lineHeatKernel t n : ℝ) : ℂ) = ∫ θ in (-Real.pi)..Real.pi, cexp (I * n * (θ : ℂ)) * heatSymbol t θ := by
  have hpt (θ : ℝ) : cexp (I * n * (θ : ℂ)) * heatSymbol t θ =
      ((Real.exp (-(2 * t * (1 - Real.cos θ))) * Real.cos (n * θ) : ℝ) : ℂ) +
        I * ((Real.exp (-(2 * t * (1 - Real.cos θ))) * Real.sin (n * θ) : ℝ) : ℂ) := by
    rw [heatSymbol, show I * n * (θ : ℂ) = ((n * θ : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I]
    push_cast; ring
  have i1 : IntervalIntegrable (fun θ : ℝ => ((Real.exp (-(2 * t * (1 - Real.cos θ))) * Real.cos (n * θ) : ℝ) : ℂ))
      volume (-Real.pi) Real.pi := (by fun_prop : Continuous _).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun θ : ℝ => I * ((Real.exp (-(2 * t * (1 - Real.cos θ))) * Real.sin (n * θ) : ℝ) : ℂ))
      volume (-Real.pi) Real.pi := (by fun_prop : Continuous _).intervalIntegrable _ _
  have hpi : (Real.pi : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  simp_rw [hpt]
  rw [intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_ofReal, integral_sin_symbol, lineHeatKernel]
  push_cast; field_simp; ring

/-- The heat kernel on the contour moved by `iτ`. -/
theorem lineHeatKernel_shift (t τ : ℝ) (n : ℤ) :
    2 * (Real.pi : ℂ) * ((lineHeatKernel t n : ℝ) : ℂ) =
      ∫ θ in (-Real.pi)..Real.pi, cexp (I * n * ((θ : ℂ) + τ * I)) * heatSymbol t ((θ : ℂ) + τ * I) := by
  set f : ℂ → ℂ := fun z => cexp (I * n * z) * heatSymbol t z with hf
  have hd : Differentiable ℂ f := (by fun_prop : Differentiable ℂ fun z : ℂ => cexp (I * n * z)).mul (differentiable_heatSymbol t)
  have hper (z : ℂ) : f (z + 2 * Real.pi) = f z := by
    have h1 : cexp (I * n * (z + 2 * Real.pi)) = cexp (I * n * z) := by
      rw [show I * n * (z + 2 * Real.pi) = I * n * z + (n : ℂ) * (2 * Real.pi * I) by ring, Complex.exp_add,
        Complex.exp_int_mul_two_pi_mul_I, mul_one]
    simp only [hf, heatSymbol, h1, Complex.cos_add_two_pi]
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f ((-Real.pi : ℝ) : ℂ)
    ((Real.pi : ℝ) + τ * I) hd.differentiableOn
  simp only [Complex.ofReal_re, Complex.add_re, Complex.mul_re, Complex.I_re, mul_zero, Complex.I_im, Complex.ofReal_im,
    mul_one, sub_self, add_zero, Complex.add_im, Complex.mul_im, zero_add] at h
  have hside (y : ℝ) : f ((-Real.pi : ℝ) + y * I) = f ((Real.pi : ℝ) + y * I) := by
    rw [← hper (((-Real.pi : ℝ) : ℂ) + y * I)]; congr 1; push_cast; ring
  simp only [hside, Complex.ofReal_zero, zero_mul, add_zero] at h
  rw [lineHeatKernel_real_contour]
  linear_combination (exp := 1) h

/-! ### Real estimates -/

theorem symbol_exponent_le {t : ℝ} (ht : 0 ≤ t) {θ : ℝ} (hθ : |θ| ≤ Real.pi) :
    -(2 * t * (1 - Real.cos θ)) ≤ -(4 * t / Real.pi ^ 2 * θ ^ 2) := by
  have h : 2 / Real.pi ^ 2 * θ ^ 2 ≤ 1 - Real.cos θ := by linarith [Real.cos_le_one_sub_mul_cos_sq hθ]
  have h4 := mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ 2 * t)
  have h5 : 2 * t * (2 / Real.pi ^ 2 * θ ^ 2) = 4 * t / Real.pi ^ 2 * θ ^ 2 := by ring
  linarith

/-- The constant of `quartic_mul_gaussian_le`. -/
@[expose] noncomputable def quarticConst (a : ℝ) : ℝ := (Nat.factorial 4 : ℝ) * Real.exp (a + Real.pi ^ 2 / 8)

theorem quartic_mul_gaussian_le {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) (θ : ℝ) :
    (√t * |θ| + a) ^ 4 * Real.exp (-(4 * t / Real.pi ^ 2 * θ ^ 2)) ≤ quarticConst a * Real.exp (-(2 * t / Real.pi ^ 2 * θ ^ 2)) := by
  have hpi := Real.pi_pos
  set y : ℝ := √t * |θ| with hy
  have hy0 : 0 ≤ y := by positivity
  have hy2 : y ^ 2 = t * θ ^ 2 := by rw [hy, mul_pow, Real.sq_sqrt ht, sq_abs]
  have h1 := Real.pow_div_factorial_le_exp _ (add_nonneg hy0 ha) 4
  rw [div_le_iff₀ (by positivity)] at h1
  have h2 : y + a ≤ a + Real.pi ^ 2 / 8 + 2 / Real.pi ^ 2 * y ^ 2 := by
    have h : 2 / Real.pi ^ 2 * y ^ 2 - y + Real.pi ^ 2 / 8 = 2 / Real.pi ^ 2 * (y - Real.pi ^ 2 / 4) ^ 2 := by
      field_simp; ring
    have : 0 ≤ 2 / Real.pi ^ 2 * (y - Real.pi ^ 2 / 4) ^ 2 := by positivity
    linarith
  calc (y + a) ^ 4 * Real.exp (-(4 * t / Real.pi ^ 2 * θ ^ 2))
      ≤ Real.exp (a + Real.pi ^ 2 / 8 + 2 / Real.pi ^ 2 * y ^ 2) * (Nat.factorial 4 : ℝ) *
          Real.exp (-(4 * t / Real.pi ^ 2 * θ ^ 2)) := by
        gcongr; exact h1.trans (by gcongr)
    _ = (Nat.factorial 4 : ℝ) * (Real.exp (a + Real.pi ^ 2 / 8 + 2 / Real.pi ^ 2 * y ^ 2) *
          Real.exp (-(4 * t / Real.pi ^ 2 * θ ^ 2))) := by ring
    _ = _ := by
        rw [quarticConst, mul_assoc, ← Real.exp_add, ← Real.exp_add, hy2]; congr 2; ring

theorem integrable_gaussian_rest {t : ℝ} (ht : 0 < t) : Integrable fun θ : ℝ => Real.exp (-(2 * t / Real.pi ^ 2 * θ ^ 2)) := by
  simpa only [neg_mul] using integrable_exp_neg_mul_sq (b := 2 * t / Real.pi ^ 2) (by positivity)

theorem integral_gaussian_rest {t : ℝ} (ht : 0 < t) :
    ∫ θ : ℝ, Real.exp (-(2 * t / Real.pi ^ 2 * θ ^ 2)) = √(Real.pi ^ 3 / 2) * (√t)⁻¹ := by
  have h := integral_gaussian (2 * t / Real.pi ^ 2)
  simp only [neg_mul] at h
  rw [h, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
  congr 1
  field_simp

/-- `2t(cosh τ - 1)` is bounded for `|τ| = a/√t` and `t ≥ 1`. -/
theorem cosh_shift_le {a t τ : ℝ} (ht : 1 ≤ t) (hτ : t * τ ^ 2 = a ^ 2) :
    2 * t * (Real.cosh τ - 1) ≤ a ^ 2 * Real.exp (a ^ 2 / 2) := by
  have hle : τ ^ 2 ≤ a ^ 2 := by nlinarith [sq_nonneg τ]
  have h1 : Real.cosh τ - 1 ≤ τ ^ 2 / 2 * Real.exp (τ ^ 2 / 2) := by
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(τ ^ 2 / 2))) (Real.exp_pos (τ ^ 2 / 2)).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
    linarith [Real.cosh_le_exp_half_sq τ]
  calc 2 * t * (Real.cosh τ - 1) ≤ 2 * t * (τ ^ 2 / 2 * Real.exp (τ ^ 2 / 2)) := by gcongr
    _ = a ^ 2 * Real.exp (τ ^ 2 / 2) := by rw [← hτ]; ring
    _ ≤ a ^ 2 * Real.exp (a ^ 2 / 2) := by gcongr

end Phi44Eps.Proofs.HeatShape
