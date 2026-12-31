module

public import SigmaModel.Proofs.Obs.Fold.LaplaceForm
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! The transverse rate and longitudinal factorization for the Laplacian (L3138-L3142). -/

public section

open Real Set

namespace SigmaModel.LocLogDetStrip

/-- The transverse rate on the unit interval. -/
@[expose] noncomputable def rate (s : ℝ) : ℝ := 2 * arsinh (sin (π * s))

/-- The logarithmic correction of a longitudinal product. -/
@[expose] noncomputable def correction (a : ℝ) : ℝ := log (1 - exp (-a))

/-- The nearest-neighbor symbol in longitudinal and transverse angles. -/
@[expose] noncomputable def symbol (x y : ℝ) : ℝ := 4 - 2 * cos x - 2 * cos y

theorem symbol_eq (p : Fin 2 → ℝ) :
    formSymbol laplaceForm p = symbol (p 0) (p 1) := by
  rw [LaplaceForm.proof.2, latticeSymbol, Fin.sum_univ_two]
  unfold symbol
  ring

@[simp] theorem rate_zero : rate 0 = 0 := by simp [rate]

@[simp] theorem rate_one : rate 1 = 0 := by simp [rate]

theorem rate_pos {s : ℝ} (h₀ : 0 < s) (h₁ : s < 1) : 0 < rate s := by
  apply mul_pos (by norm_num)
  exact arsinh_pos_iff.mpr (sin_pos_of_pos_of_lt_pi (mul_pos pi_pos h₀) (by nlinarith [pi_pos]))

theorem rate_reflect (s : ℝ) : rate (1 - s) = rate s := by
  rw [rate, rate, mul_sub, mul_one, sin_pi_sub]

theorem rate_smooth {n : WithTop ℕ∞} : ContDiff ℝ n rate := by
  unfold rate
  fun_prop

theorem rate_hasDerivAt (s : ℝ) :
    HasDerivAt rate (2 * ((π * cos (π * s)) *
      (√(1 + sin (π * s) ^ 2))⁻¹)) s := by
  have hsin := (hasDerivAt_sin (π * s)).comp s ((hasDerivAt_id s).const_mul π)
  convert ((hasDerivAt_arsinh (sin (π * s))).comp s hsin).const_mul 2 using 1
  · ext x
    simp only [rate, Function.comp_apply]
  · ring

theorem symbol_factor (x s : ℝ) :
    symbol x (2 * π * s) =
      exp (rate s) * ‖Complex.exp ((x : ℂ) * Complex.I) - (exp (-rate s) : ℝ)‖ ^ 2 := by
  have hcosh : 2 * cosh (rate s) = 4 - 2 * cos (2 * π * s) := by
    rw [rate, cosh_two_mul, cosh_arsinh, sinh_arsinh, sq_sqrt (by positivity),
      show 2 * π * s = 2 * (π * s) by ring, cos_two_mul']
    linarith [sin_sq_add_cos_sq (π * s)]
  have hs : symbol x (2 * π * s) = 2 * cosh (rate s) - 2 * cos x := by
    rw [symbol, hcosh]
    ring
  rw [hs, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  rw [Real.cosh_eq, exp_neg]
  have he := exp_pos (rate s)
  field_simp
  nlinarith [congrArg (fun z : ℝ => exp (rate s) ^ 2 * z) (sin_sq_add_cos_sq x)]

end SigmaModel.LocLogDetStrip