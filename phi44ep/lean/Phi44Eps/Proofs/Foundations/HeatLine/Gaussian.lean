module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Gaussian estimates for the heat kernel of `ℤ`

On `[-π, π]` the symbol `e^{-2t(1-cos θ)}` is at most `e^{-4tθ²/π²}`. A power of `√t |θ|` is absorbed by half of the exponent (`pow_le_gaussian`), and
the rest has the integral `√(π³/2)/√t` (`integral_gaussian_half`).
-/

public section

open MeasureTheory

namespace Phi44Eps.Proofs.HeatLine

theorem symbol_le_gaussian {t : ℝ} (ht : 0 ≤ t) {θ : ℝ} (hθ : |θ| ≤ Real.pi) :
    Real.exp (-(2 * t * (1 - Real.cos θ))) ≤ Real.exp (-(4 * t / Real.pi ^ 2 * θ ^ 2)) := by
  apply Real.exp_le_exp.mpr
  have h : 2 / Real.pi ^ 2 * θ ^ 2 ≤ 1 - Real.cos θ := by linarith [Real.cos_le_one_sub_mul_cos_sq hθ]
  have h4 := mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ 2 * t)
  have h5 : 2 * t * (2 / Real.pi ^ 2 * θ ^ 2) = 4 * t / Real.pi ^ 2 * θ ^ 2 := by ring
  linarith

/-- The constant of `pow_le_gaussian`. -/
@[expose] noncomputable def powConst (k : ℕ) (a : ℝ) : ℝ := k.factorial * Real.exp (a + Real.pi ^ 2 / 8)

theorem powConst_pos (k : ℕ) (a : ℝ) : 0 < powConst k a := by unfold powConst; positivity

theorem pow_le_gaussian (k : ℕ) {a y : ℝ} (ha : 0 ≤ a) (hy : 0 ≤ y) :
    (y + a) ^ k ≤ powConst k a * Real.exp (2 / Real.pi ^ 2 * y ^ 2) := by
  have hpi := Real.pi_pos
  have h1 := Real.pow_div_factorial_le_exp _ (add_nonneg hy ha) k
  rw [div_le_iff₀ (by positivity)] at h1
  have h2 : y + a ≤ a + Real.pi ^ 2 / 8 + 2 / Real.pi ^ 2 * y ^ 2 := by
    have h : 2 / Real.pi ^ 2 * y ^ 2 - y + Real.pi ^ 2 / 8 = 2 / Real.pi ^ 2 * (y - Real.pi ^ 2 / 4) ^ 2 := by
      field_simp; ring
    have : 0 ≤ 2 / Real.pi ^ 2 * (y - Real.pi ^ 2 / 4) ^ 2 := by positivity
    linarith
  calc (y + a) ^ k ≤ Real.exp (y + a) * k.factorial := h1
    _ ≤ Real.exp (a + Real.pi ^ 2 / 8 + 2 / Real.pi ^ 2 * y ^ 2) * k.factorial := by gcongr
    _ = _ := by rw [Real.exp_add, powConst]; ring

/-- `pow_le_gaussian` at `y = √t |θ|`, with half of the exponent of the symbol. -/
theorem pow_mul_gaussian_le (k : ℕ) {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) (θ : ℝ) :
    (√t * |θ| + a) ^ k * Real.exp (-(4 * t / Real.pi ^ 2 * θ ^ 2)) ≤
      powConst k a * Real.exp (-(2 * t / Real.pi ^ 2 * θ ^ 2)) := by
  have h := mul_le_mul_of_nonneg_right (pow_le_gaussian k ha (by positivity : 0 ≤ √t * |θ|))
    (Real.exp_pos (-(4 * t / Real.pi ^ 2 * θ ^ 2))).le
  rw [mul_assoc, ← Real.exp_add] at h
  convert h using 3
  rw [mul_pow, Real.sq_sqrt ht, sq_abs]; ring

theorem integrable_gaussian_half {t : ℝ} (ht : 0 < t) :
    Integrable fun θ : ℝ => Real.exp (-(2 * t / Real.pi ^ 2 * θ ^ 2)) := by
  simpa only [neg_mul] using integrable_exp_neg_mul_sq (b := 2 * t / Real.pi ^ 2) (by positivity)

theorem integral_gaussian_half {t : ℝ} (ht : 0 < t) :
    ∫ θ : ℝ, Real.exp (-(2 * t / Real.pi ^ 2 * θ ^ 2)) = √(Real.pi ^ 3 / 2) * (√t)⁻¹ := by
  have h := integral_gaussian (2 * t / Real.pi ^ 2)
  simp only [neg_mul] at h
  rw [h, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
  congr 1
  field_simp

theorem intervalIntegral_gaussian_half_le {t : ℝ} (ht : 0 < t) :
    ∫ θ in (-Real.pi)..Real.pi, Real.exp (-(2 * t / Real.pi ^ 2 * θ ^ 2)) ≤ √(Real.pi ^ 3 / 2) * (√t)⁻¹ := by
  rw [← integral_gaussian_half ht, intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  exact setIntegral_le_integral (integrable_gaussian_half ht) (Filter.Eventually.of_forall fun θ => (Real.exp_pos _).le)

end Phi44Eps.Proofs.HeatLine
