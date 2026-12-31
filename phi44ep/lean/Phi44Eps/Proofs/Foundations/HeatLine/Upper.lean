module

public import Phi44Eps.Statements.Foundations.FndA.HeatKernel
import Phi44Eps.Proofs.Foundations.HeatLine.Fourier
import Phi44Eps.Proofs.Foundations.HeatLine.Gaussian
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# The heat kernel of `ℤ`: the upper bound for differences

`paper/phi44eps.tex`, (e.ferro.heat), line 970. The `k`-th difference of `p_t` is the Fourier coefficient of `(e^{iθ}-1)^k e^{-2t(1-cos θ)}`. This is an entire function of
period `2π`, so the contour can be moved to `θ + iτ`, with `τ = ±a/√t`. This gives the factor `e^{-a|n|/√t}`; the other factors are bounded for `t ≥ 1`.
-/

public section

open MeasureTheory Complex

namespace Phi44Eps.Proofs.HeatLine

private noncomputable def diffIntegrand (k : ℕ) (t : ℝ) (n : ℤ) (z : ℂ) : ℂ :=
  cexp (I * n * z) * (cexp (I * z) - 1) ^ k * lineSymbol t z

private theorem differentiable_diffIntegrand (k : ℕ) (t : ℝ) (n : ℤ) : Differentiable ℂ (diffIntegrand k t n) :=
  (by fun_prop : Differentiable ℂ fun z : ℂ => cexp (I * n * z) * (cexp (I * z) - 1) ^ k).mul (differentiable_lineSymbol t)

private theorem diffIntegrand_periodic (k : ℕ) (t : ℝ) (n : ℤ) (z : ℂ) :
    diffIntegrand k t n (z + 2 * Real.pi) = diffIntegrand k t n z := by
  have h1 : cexp (I * n * (z + 2 * Real.pi)) = cexp (I * n * z) := by
    rw [show I * n * (z + 2 * Real.pi) = I * n * z + (n : ℂ) * (2 * Real.pi * I) by ring, Complex.exp_add,
      Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have h2 : cexp (I * (z + 2 * Real.pi)) = cexp (I * z) := by
    rw [show I * (z + 2 * Real.pi) = I * z + 2 * Real.pi * I by ring, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  rw [diffIntegrand, diffIntegrand, lineSymbol, lineSymbol, h1, h2, Complex.cos_add_two_pi]

/-- The contour moved by `iτ`. -/
private theorem integral_diffIntegrand_shift (k : ℕ) (t : ℝ) (n : ℤ) (τ : ℝ) :
    ∫ θ in (-Real.pi)..Real.pi, diffIntegrand k t n ((θ : ℂ) + τ * I) =
      ∫ θ in (-Real.pi)..Real.pi, diffIntegrand k t n (θ : ℂ) := by
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn (diffIntegrand k t n) ((-Real.pi : ℝ) : ℂ)
    ((Real.pi : ℝ) + τ * I) (differentiable_diffIntegrand k t n).differentiableOn
  simp only [Complex.ofReal_re, Complex.add_re, Complex.mul_re, Complex.I_re, mul_zero, Complex.I_im, Complex.ofReal_im,
    mul_one, sub_self, add_zero, Complex.add_im, Complex.mul_im, zero_add] at h
  have hside (y : ℝ) : diffIntegrand k t n ((-Real.pi : ℝ) + y * I) = diffIntegrand k t n ((Real.pi : ℝ) + y * I) := by
    rw [← diffIntegrand_periodic k t n (((-Real.pi : ℝ) : ℂ) + y * I)]; congr 1; push_cast; ring
  simp only [hside] at h
  simp only [Complex.ofReal_zero, zero_mul, add_zero] at h
  linear_combination (exp := 1) -h

private theorem lineDiff_iterate_complex (k : ℕ) (t : ℝ) : ∀ n : ℤ,
    (((lineDiff^[k] (lineHeatKernel t)) n : ℝ) : ℂ) =
      (2 * (Real.pi : ℂ))⁻¹ * ∫ θ in (-Real.pi)..Real.pi, diffIntegrand k t n (θ : ℂ) := by
  induction k with
  | zero =>
    intro n
    rw [Function.iterate_zero, id, lineHeatKernel_complex]
    simp only [diffIntegrand, pow_zero, mul_one]
  | succ k ih =>
    intro n
    have hi (m : ℤ) : IntervalIntegrable (fun θ : ℝ => diffIntegrand k t m (θ : ℂ)) volume (-Real.pi) Real.pi :=
      ((differentiable_diffIntegrand k t m).continuous.comp Complex.continuous_ofReal).intervalIntegrable _ _
    have hs (z : ℂ) : diffIntegrand (k + 1) t n z = diffIntegrand k t (n + 1) z - diffIntegrand k t n z := by
      have : cexp (I * ((n + 1 : ℤ) : ℂ) * z) = cexp (I * n * z) * cexp (I * z) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [diffIntegrand, diffIntegrand, diffIntegrand, this]; ring
    simp_rw [hs]
    rw [intervalIntegral.integral_sub (hi _) (hi _), mul_sub, ← ih, ← ih, Function.iterate_succ_apply', lineDiff]
    push_cast; rfl

private theorem abs_exp_sub_one_le_mul (x : ℝ) : |Real.exp x - 1| ≤ |x| * Real.exp |x| := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (by linarith [Real.add_one_le_exp x])]
    have h1 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h1
    linarith
  · rw [abs_of_nonpos h, abs_of_nonpos (by linarith [Real.exp_le_one_iff.mpr h])]
    have h1 := Real.add_one_le_exp x
    have h2 : 1 ≤ Real.exp (-x) := Real.one_le_exp (by linarith)
    nlinarith

private theorem norm_exp_shift_sub_one_le (θ τ : ℝ) :
    ‖cexp (I * ((θ : ℂ) + τ * I)) - 1‖ ≤ (|θ| + |τ|) * Real.exp |τ| := by
  have e : cexp (I * ((θ : ℂ) + τ * I)) - 1 =
      ((Real.exp (-τ) : ℝ) : ℂ) * (cexp (I * θ) - 1) + ((Real.exp (-τ) - 1 : ℝ) : ℂ) := by
    have : I * ((θ : ℂ) + τ * I) = I * θ + ((-τ : ℝ) : ℂ) := by
      push_cast; linear_combination (τ : ℂ) * Complex.I_sq
    rw [this, Complex.exp_add, ← Complex.ofReal_exp]
    push_cast; ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.abs_exp]
  have h1 : Real.exp (-τ) ≤ Real.exp |τ| := Real.exp_le_exp.mpr (neg_le_abs τ)
  have h2 : ‖cexp (I * θ) - 1‖ ≤ |θ| := by simpa using Real.norm_exp_I_mul_ofReal_sub_one_le (x := θ)
  have h3 := abs_exp_sub_one_le_mul (-τ)
  rw [abs_neg] at h3
  have h4 := mul_le_mul h1 h2 (norm_nonneg _) (Real.exp_pos _).le
  linarith

private theorem norm_lineSymbol_shift_le {t : ℝ} (ht : 0 ≤ t) (θ τ : ℝ) :
    ‖lineSymbol t ((θ : ℂ) + τ * I)‖ ≤ Real.exp (2 * t * (Real.cosh τ - 1)) * Real.exp (-(2 * t * (1 - Real.cos θ))) := by
  have hre : (-(2 * (t : ℂ) * (1 - Complex.cos ((θ : ℂ) + τ * I)))).re = -(2 * t * (1 - Real.cos θ * Real.cosh τ)) := by
    rw [Complex.cos_add_mul_I]
    simp [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
  rw [lineSymbol, Complex.norm_exp, hre, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h1 : 0 ≤ 1 - Real.cos θ := by linarith [Real.cos_le_one θ]
  have h2 : 0 ≤ Real.cosh τ - 1 := by linarith [Real.one_le_cosh τ]
  have h3 : 2 * t * (Real.cosh τ - 1) + -(2 * t * (1 - Real.cos θ)) - -(2 * t * (1 - Real.cos θ * Real.cosh τ)) =
      2 * (t * ((Real.cosh τ - 1) * (1 - Real.cos θ))) := by ring
  have h4 := mul_nonneg ht (mul_nonneg h2 h1)
  linarith

/-- `2t(cosh(a/√t) - 1)` is bounded for `t ≥ 1`. -/
private theorem cosh_bound {a t τ : ℝ} (ht : 1 ≤ t) (hτ : t * τ ^ 2 = a ^ 2) :
    2 * t * (Real.cosh τ - 1) ≤ a ^ 2 * Real.exp (a ^ 2 / 2) := by
  have hle : τ ^ 2 ≤ a ^ 2 := by nlinarith [sq_nonneg τ]
  have h1 : Real.cosh τ - 1 ≤ τ ^ 2 / 2 * Real.exp (τ ^ 2 / 2) := by
    have h := abs_exp_sub_one_le_mul (τ ^ 2 / 2)
    rw [abs_of_nonneg (by positivity : 0 ≤ τ ^ 2 / 2)] at h
    linarith [Real.cosh_le_exp_half_sq τ, le_abs_self (Real.exp (τ ^ 2 / 2) - 1)]
  calc 2 * t * (Real.cosh τ - 1) ≤ 2 * t * (τ ^ 2 / 2 * Real.exp (τ ^ 2 / 2)) := by gcongr
    _ = a ^ 2 * Real.exp (τ ^ 2 / 2) := by rw [← hτ]; ring
    _ ≤ a ^ 2 * Real.exp (a ^ 2 / 2) := by gcongr

/-- The constant of the upper bound before the integration. -/
private noncomputable def shiftConst (k : ℕ) (a : ℝ) : ℝ :=
  Real.exp a ^ k * powConst k a * Real.exp (a ^ 2 * Real.exp (a ^ 2 / 2))

private theorem norm_diffIntegrand_le (k : ℕ) {a t τ : ℝ} (ha : 0 < a) (ht : 1 ≤ t) (hτ : |τ| = a / √t) (n : ℤ) {θ : ℝ}
    (hθ : |θ| ≤ Real.pi) :
    ‖diffIntegrand k t n ((θ : ℂ) + τ * I)‖ ≤
      Real.exp (-(n * τ)) * (shiftConst k a * (√t)⁻¹ ^ k) * Real.exp (-(2 * t / Real.pi ^ 2 * θ ^ 2)) := by
  have ht0 : 0 ≤ t := by linarith
  have hs : 0 < √t := Real.sqrt_pos.mpr (by linarith)
  have hs1 : 1 ≤ √t := Real.one_le_sqrt.mpr ht
  have hτa : |τ| ≤ a := by rw [hτ]; exact div_le_self ha.le hs1
  have hτ2 : t * τ ^ 2 = a ^ 2 := by
    rw [← sq_abs τ, hτ, div_pow, Real.sq_sqrt ht0]; field_simp
  have n1 : ‖cexp (I * n * ((θ : ℂ) + τ * I))‖ = Real.exp (-(n * τ)) := by
    rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re, Complex.mul_im]
  have n2 : ‖cexp (I * ((θ : ℂ) + τ * I)) - 1‖ ^ k ≤ Real.exp a ^ k * ((√t)⁻¹ ^ k * (√t * |θ| + a) ^ k) := by
    rw [← mul_pow, ← mul_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ((norm_exp_shift_sub_one_le θ τ).trans ?_) k
    have e : (√t)⁻¹ * (√t * |θ| + a) = |θ| + |τ| := by rw [hτ]; field_simp
    rw [e, mul_comm]
    gcongr
  have n3 : ‖lineSymbol t ((θ : ℂ) + τ * I)‖ ≤
      Real.exp (a ^ 2 * Real.exp (a ^ 2 / 2)) * Real.exp (-(4 * t / Real.pi ^ 2 * θ ^ 2)) := by
    refine (norm_lineSymbol_shift_le ht0 θ τ).trans ?_
    exact mul_le_mul (Real.exp_le_exp.mpr (cosh_bound ht hτ2)) (symbol_le_gaussian ht0 hθ) (Real.exp_pos _).le (Real.exp_pos _).le
  have n4 := pow_mul_gaussian_le k ha.le ht0 θ
  rw [diffIntegrand, norm_mul, norm_mul, norm_pow, n1]
  calc Real.exp (-(n * τ)) * ‖cexp (I * ((θ : ℂ) + τ * I)) - 1‖ ^ k * ‖lineSymbol t ((θ : ℂ) + τ * I)‖
      ≤ Real.exp (-(n * τ)) * (Real.exp a ^ k * ((√t)⁻¹ ^ k * (√t * |θ| + a) ^ k)) *
          (Real.exp (a ^ 2 * Real.exp (a ^ 2 / 2)) * Real.exp (-(4 * t / Real.pi ^ 2 * θ ^ 2))) := by gcongr
    _ = Real.exp (-(n * τ)) * (Real.exp a ^ k * (√t)⁻¹ ^ k * Real.exp (a ^ 2 * Real.exp (a ^ 2 / 2))) *
          ((√t * |θ| + a) ^ k * Real.exp (-(4 * t / Real.pi ^ 2 * θ ^ 2))) := by ring
    _ ≤ Real.exp (-(n * τ)) * (Real.exp a ^ k * (√t)⁻¹ ^ k * Real.exp (a ^ 2 * Real.exp (a ^ 2 / 2))) *
          (powConst k a * Real.exp (-(2 * t / Real.pi ^ 2 * θ ^ 2))) := by gcongr
    _ = _ := by rw [shiftConst]; ring

/-- The shift with the sign of `n`. -/
private theorem exists_shift (n : ℤ) {b : ℝ} (hb : 0 ≤ b) : ∃ τ : ℝ, |τ| = b ∧ (n : ℝ) * τ = b * |(n : ℝ)| := by
  rcases le_total 0 (n : ℝ) with h | h
  · exact ⟨b, abs_of_nonneg hb, by rw [abs_of_nonneg h, mul_comm]⟩
  · exact ⟨-b, by rw [abs_neg, abs_of_nonneg hb], by rw [abs_of_nonpos h]; ring⟩

/-- The upper bound for `k` differences, with any exponential rate `a/√t`. -/
theorem abs_lineDiff_iterate_le (k : ℕ) (a : ℝ) (ha : 0 < a) : ∃ C : ℝ, ∀ t : ℝ, 1 ≤ t → ∀ n : ℤ,
    |(lineDiff^[k] (lineHeatKernel t)) n| ≤ C * t ^ (-((1 + k : ℝ) / 2)) * Real.exp (-(a * |(n : ℝ)| / √t)) := by
  refine ⟨(2 * Real.pi)⁻¹ * (shiftConst k a * √(Real.pi ^ 3 / 2)), fun t ht n => ?_⟩
  have ht0 : 0 < t := by linarith
  obtain ⟨τ, hτ, hn⟩ := exists_shift n (by positivity : 0 ≤ a / √t)
  have hrate : Real.exp (-(n * τ)) = Real.exp (-(a * |(n : ℝ)| / √t)) := by rw [hn]; congr 2; ring
  have hpow : t ^ (-((1 + k : ℝ) / 2)) = (√t)⁻¹ ^ k * (√t)⁻¹ := by
    rw [← pow_succ, inv_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ht0.le, ← Real.rpow_neg ht0.le]
    congr 1; push_cast; ring
  have hK : 0 ≤ shiftConst k a := by have := powConst_pos k a; unfold shiftConst; positivity
  have hle : ‖∫ θ in (-Real.pi)..Real.pi, diffIntegrand k t n ((θ : ℂ) + τ * I)‖ ≤
      ∫ θ in (-Real.pi)..Real.pi,
        Real.exp (-(n * τ)) * (shiftConst k a * (√t)⁻¹ ^ k) * Real.exp (-(2 * t / Real.pi ^ 2 * θ ^ 2)) := by
    apply intervalIntegral.norm_integral_le_of_norm_le (by linarith [Real.pi_pos])
    · exact Filter.Eventually.of_forall fun θ hθ => norm_diffIntegrand_le k ha ht hτ n (abs_le.mpr ⟨hθ.1.le, hθ.2⟩)
    · exact (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [intervalIntegral.integral_const_mul, integral_diffIntegrand_shift] at hle
  have habs : |(lineDiff^[k] (lineHeatKernel t)) n| =
      (2 * Real.pi)⁻¹ * ‖∫ θ in (-Real.pi)..Real.pi, diffIntegrand k t n (θ : ℂ)‖ := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, lineDiff_iterate_complex, norm_mul]
    congr 1
    rw [norm_inv, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]; simp
  rw [habs]
  calc (2 * Real.pi)⁻¹ * ‖∫ θ in (-Real.pi)..Real.pi, diffIntegrand k t n (θ : ℂ)‖
      ≤ (2 * Real.pi)⁻¹ * (Real.exp (-(n * τ)) * (shiftConst k a * (√t)⁻¹ ^ k) * (√(Real.pi ^ 3 / 2) * (√t)⁻¹)) := by
        have := intervalIntegral_gaussian_half_le ht0
        refine mul_le_mul_of_nonneg_left (hle.trans ?_) (by positivity)
        gcongr
    _ = _ := by rw [hrate, hpow]; ring

end Phi44Eps.Proofs.HeatLine
