module

public import Phi44Eps.Proofs.Foundations.LeeYang.Transform
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.EulerSineProd

/-!
# The factors `(cosh(δz) - cos θ)/(1 - cos θ)`

Background F7 (`Phi44Eps.NewmanProductSigns.Stmt`): "by Euler's product for the sine each factor is `∏_{k ∈ ℤ}(1 + δ²z²/(θ + 2πk)²)`".

`isNewmanFunction_cosh_factor`: for `0 < θ ≤ π` the factor has the form of e.ferro.LY. With `a = θ/2π` and `t = δz/2π`,
`cosh(δz) - cos θ = 2 sin(π(a + it)) sin(π(a - it))` and `1 - cos θ = 2 sin(πa)²`. The quotient of the partial products of Euler is
`(1 + t²/a²) ∏_{j=1}^n (1 + t²/(j - a)²)(1 + t²/(j + a)²)`, a finite product of the class with a bound that does not depend on `n`, and the class is closed under limits.
-/

public section

open Filter Finset
open scoped Topology

namespace Phi44Eps.Proofs.LeeYang

/-- The partial products of Euler's product for `sin(πw)`. -/
private noncomputable def eulerPartial (n : ℕ) (w : ℂ) : ℂ := Real.pi * w * ∏ j ∈ range n, ((1 : ℂ) - w ^ 2 / ((j : ℂ) + 1) ^ 2)

/-- The quotient of the partial products. -/
private noncomputable def factorPartial (a c : ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  (1 + (((c / a) ^ 2 : ℝ) : ℂ) * z ^ 2) *
    ∏ j ∈ range n, ((1 + (((c / (j + 1 - a)) ^ 2 : ℝ) : ℂ) * z ^ 2) * (1 + (((c / (j + 1 + a)) ^ 2 : ℝ) : ℂ) * z ^ 2))

private theorem eulerPartial_mul {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (c : ℝ) (n : ℕ) (z : ℂ) :
    eulerPartial n (a + c * z * Complex.I) * eulerPartial n (a - c * z * Complex.I) = eulerPartial n a ^ 2 * factorPartial a c n z := by
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  have ha : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha0.ne'
  have hj : ∀ j : ℕ, (1 - ((a : ℂ) + c * z * Complex.I) ^ 2 / ((j : ℂ) + 1) ^ 2) * (1 - ((a : ℂ) - c * z * Complex.I) ^ 2 / ((j : ℂ) + 1) ^ 2) =
      (1 - (a : ℂ) ^ 2 / ((j : ℂ) + 1) ^ 2) ^ 2 *
        ((1 + (((c / (j + 1 - a)) ^ 2 : ℝ) : ℂ) * z ^ 2) * (1 + (((c / (j + 1 + a)) ^ 2 : ℝ) : ℂ) * z ^ 2)) := fun j => by
    have h0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have h1 : ((j : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero j
    have h2 : ((j : ℂ) + 1 - a) ≠ 0 := by
      have : ((j + 1 - a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
      exact_mod_cast this
    have h3 : ((j : ℂ) + 1 + a) ≠ 0 := by
      have : ((j + 1 + a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
      exact_mod_cast this
    have e1 : (1 - ((a : ℂ) + c * z * Complex.I) ^ 2 / ((j : ℂ) + 1) ^ 2) * (1 - ((a : ℂ) - c * z * Complex.I) ^ 2 / ((j : ℂ) + 1) ^ 2) =
        (((j : ℂ) + 1 - a) ^ 2 + (c * z) ^ 2) * (((j : ℂ) + 1 + a) ^ 2 + (c * z) ^ 2) / ((j : ℂ) + 1) ^ 4 := by
      field_simp
      linear_combination (2 * (a : ℂ) ^ 2 * c ^ 2 * z ^ 2 - 2 * ((j : ℂ) + 1) ^ 2 * c ^ 2 * z ^ 2 + 0 + (c * z) ^ 4 * (Complex.I ^ 2 - 1)
        - 4 * (a : ℂ) ^ 2 * c ^ 2 * z ^ 2) * hI
    rw [e1]
    push_cast
    field_simp
    ring
  have hp : (∏ j ∈ range n, (1 - ((a : ℂ) + c * z * Complex.I) ^ 2 / ((j : ℂ) + 1) ^ 2)) *
      ∏ j ∈ range n, (1 - ((a : ℂ) - c * z * Complex.I) ^ 2 / ((j : ℂ) + 1) ^ 2) =
      (∏ j ∈ range n, (1 - (a : ℂ) ^ 2 / ((j : ℂ) + 1) ^ 2)) ^ 2 *
        ∏ j ∈ range n, ((1 + (((c / (j + 1 - a)) ^ 2 : ℝ) : ℂ) * z ^ 2) * (1 + (((c / (j + 1 + a)) ^ 2 : ℝ) : ℂ) * z ^ 2)) := by
    rw [← prod_pow, ← prod_mul_distrib, ← prod_mul_distrib]
    exact prod_congr rfl fun j _ => hj j
  have h0 : ((a : ℂ) + c * z * Complex.I) * (a - c * z * Complex.I) = a ^ 2 * (1 + (((c / a) ^ 2 : ℝ) : ℂ) * z ^ 2) := by
    push_cast
    field_simp
    linear_combination (-(c : ℂ) ^ 2 * z ^ 2) * hI
  rw [eulerPartial, eulerPartial, eulerPartial, factorPartial, mul_mul_mul_comm, hp]
  generalize (∏ j ∈ range n, (1 - (a : ℂ) ^ 2 / ((j : ℂ) + 1) ^ 2)) = P
  generalize (∏ j ∈ range n, ((1 + (((c / (j + 1 - a)) ^ 2 : ℝ) : ℂ) * z ^ 2) * (1 + (((c / (j + 1 + a)) ^ 2 : ℝ) : ℂ) * z ^ 2))) = Q
  linear_combination ((Real.pi : ℂ) ^ 2 * P ^ 2 * Q) * h0

private theorem eulerPartial_ne_zero {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (n : ℕ) : eulerPartial n a ≠ 0 := by
  refine mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero) (Complex.ofReal_ne_zero.2 ha0.ne')) (prod_ne_zero_iff.2 fun j _ => ?_)
  have h0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have h : (1 - a ^ 2 / ((j : ℝ) + 1) ^ 2 : ℝ) ≠ 0 := by
    have : a ^ 2 / ((j : ℝ) + 1) ^ 2 < 1 := by
      rw [div_lt_one (by positivity)]
      exact pow_lt_pow_left₀ (by linarith) ha0.le two_ne_zero
    linarith
  exact_mod_cast Complex.ofReal_ne_zero.2 h

private theorem isNewmanFunction_factorPartial {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1 / 2) (c : ℝ) (n : ℕ) :
    IsNewmanFunction (2 * (c / a) ^ 2 + ∑' j : ℕ, 16 * c ^ 2 * (1 / ((j : ℝ) + 1)) ^ 2) (factorPartial a c n) := by
  have h : IsNewmanFunction (2 * (c / a) ^ 2 + ∑ j ∈ range n, (2 * (c / (j + 1 - a)) ^ 2 + 2 * (c / (j + 1 + a)) ^ 2)) (factorPartial a c n) :=
    (IsNewmanFunction.factor (sq_nonneg _)).mul
      (IsNewmanFunction.prod fun j _ => (IsNewmanFunction.factor (sq_nonneg _)).mul (IsNewmanFunction.factor (sq_nonneg _)))
  refine h.mono (add_le_add le_rfl (le_trans (sum_le_sum fun j _ => ?_)
    ((summable_inv_succ_sq (16 * c ^ 2)).sum_le_tsum (range n) fun j _ => by positivity)))
  have h0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hb : ∀ d : ℝ, ((j : ℝ) + 1) / 2 ≤ d → (c / d) ^ 2 ≤ 4 * c ^ 2 * (1 / ((j : ℝ) + 1)) ^ 2 := fun d hd => by
    have hd0 : 0 < d := lt_of_lt_of_le (by positivity) hd
    calc (c / d) ^ 2 = c ^ 2 / d ^ 2 := div_pow _ _ _
      _ ≤ c ^ 2 / (((j : ℝ) + 1) / 2) ^ 2 := by gcongr
      _ = _ := by field_simp; ring
  have h1 := hb (j + 1 - a) (by linarith)
  have h2 := hb (j + 1 + a) (by linarith)
  linarith

private theorem sin_mul_sin (x y : ℂ) :
    Complex.sin (x + y * Complex.I) * Complex.sin (x - y * Complex.I) = (Complex.cosh (2 * y) - Complex.cos (2 * x)) / 2 := by
  rw [Complex.sin_add, Complex.sin_sub, Complex.sin_mul_I, Complex.cos_mul_I, Complex.cosh_two_mul, Complex.cos_two_mul]
  have h1 := Complex.sin_sq_add_cos_sq x
  have h2 := Complex.cosh_sq_sub_sinh_sq y
  linear_combination (-Complex.cos x ^ 2 * Complex.sinh y ^ 2) * Complex.I_sq + (Complex.cosh y ^ 2) * h1 + (1 / 2 - Complex.cos x ^ 2) * h2

/-- **One zero of the polynomial in `cosh(δz)`** gives a factor of the form of e.ferro.LY. -/
theorem isNewmanFunction_cosh_factor (δ : ℝ) {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ Real.pi) :
    ∃ B : ℝ, IsNewmanFunction B fun z => (Complex.cosh (δ * z) - (Real.cos θ : ℝ)) / (1 - (Real.cos θ : ℝ)) := by
  have hpi := Real.pi_pos
  set a := θ / (2 * Real.pi) with ha
  set c := δ / (2 * Real.pi) with hc
  have ha0 : 0 < a := by positivity
  have ha1 : a ≤ 1 / 2 := by rw [ha, div_le_iff₀ (by positivity)]; linarith
  refine ⟨_, IsNewmanFunction.of_tendsto (isNewmanFunction_factorPartial ha0 ha1 c) fun z => ?_⟩
  have hsin : Complex.sin (Real.pi * a) ≠ 0 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_sin]
    exact Complex.ofReal_ne_zero.2 (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)).ne'
  have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hpi.ne'
  have hlim : Tendsto (fun n => eulerPartial n (a + c * z * Complex.I) * eulerPartial n (a - c * z * Complex.I) / eulerPartial n a ^ 2) atTop
      (𝓝 (Complex.sin (Real.pi * (a + c * z * Complex.I)) * Complex.sin (Real.pi * (a - c * z * Complex.I)) / Complex.sin (Real.pi * a) ^ 2)) :=
    ((Complex.tendsto_euler_sin_prod _).mul (Complex.tendsto_euler_sin_prod _)).div ((Complex.tendsto_euler_sin_prod _).pow 2) (pow_ne_zero 2 hsin)
  have e1 : ∀ n, eulerPartial n (a + c * z * Complex.I) * eulerPartial n (a - c * z * Complex.I) / eulerPartial n a ^ 2 = factorPartial a c n z := fun n => by
    rw [eulerPartial_mul ha0 (by linarith) c n z, mul_div_cancel_left₀ _ (pow_ne_zero 2 (eulerPartial_ne_zero ha0 (by linarith) n))]
  have e2 : Complex.sin (Real.pi * (a + c * z * Complex.I)) * Complex.sin (Real.pi * (a - c * z * Complex.I)) / Complex.sin (Real.pi * a) ^ 2 =
      (Complex.cosh (δ * z) - (Real.cos θ : ℝ)) / (1 - (Real.cos θ : ℝ)) := by
    have h2 : 2 * ((Real.pi : ℂ) * a) = θ := by rw [ha]; push_cast; field_simp
    have h3 : 2 * ((Real.pi : ℂ) * c * z) = δ * z := by rw [hc]; push_cast; field_simp
    have h4 := sin_mul_sin (Real.pi * a) (Real.pi * c * z)
    have h5 := sin_mul_sin (Real.pi * a) 0
    rw [h2, h3] at h4
    simp only [h2, zero_mul, add_zero, sub_zero, mul_zero, Complex.cosh_zero] at h5
    rw [mul_add, mul_sub, ← mul_assoc, ← mul_assoc, h4, sq, h5, Complex.ofReal_cos, div_div_div_cancel_right₀ two_ne_zero]
  simp only [e1, e2] at hlim
  exact hlim

end Phi44Eps.Proofs.LeeYang
