module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import YMFlow.Lib.Gaussian.Gaussian01

/-!
# Fourier coefficients and integration by parts (Statement 4.18, Step 5)

`‖∫_{-π}^{π} u(x) e^{iRx} dx‖ ≤ |R|^{-5} ∫_{-π}^{π} ‖u⁽⁵⁾‖` for `u` of class `C⁵` near `[-π,π]` with equal
boundary values of `u, …, u⁽⁴⁾` at `±π` and an integer `R ≠ 0`; and the same on `ℝ` for `u` of class `C⁵`
with integrable derivatives.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Complex

namespace YMFlow.M1.Maxwell

/-- One integration by parts on `ℝ`. -/
private lemma ibp_line_step (R : ℝ) (hR : R ≠ 0) (v v' : ℝ → ℂ) (hv : ∀ x, HasDerivAt v (v' x) x)
    (hvi : Integrable v) (hv'i : Integrable v') :
    ∫ x, v x * Lib.Gaussian.wave R x = -(((R : ℂ) * Complex.I)⁻¹ * ∫ x, v' x * Lib.Gaussian.wave R x) := by
  have hw : ∀ x, HasDerivAt (fun y => Lib.Gaussian.wave R y / ((R : ℂ) * Complex.I)) (Lib.Gaussian.wave R x) x :=
    fun x => Lib.Gaussian.hasDerivAt_wave_div R x hR
  have hbd : ∀ x, ‖Lib.Gaussian.wave R x / ((R : ℂ) * Complex.I)‖ ≤ ‖((R : ℂ) * Complex.I)⁻¹‖ := by
    intro x
    rw [div_eq_mul_inv, norm_mul, Lib.Gaussian.norm_wave, one_mul]
  have hm : Continuous fun y => Lib.Gaussian.wave R y / ((R : ℂ) * Complex.I) := by
    unfold Lib.Gaussian.wave; fun_prop
  have h1 : Integrable (v * Lib.Gaussian.wave R) := by
    refine hvi.mul_bdd (c := 1) (Lib.Gaussian.continuous_wave R).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun x => (Lib.Gaussian.norm_wave R x).le
  have h2 : Integrable (v' * fun y => Lib.Gaussian.wave R y / ((R : ℂ) * Complex.I)) :=
    hv'i.mul_bdd hm.aestronglyMeasurable (Filter.Eventually.of_forall hbd)
  have h3 : Integrable (v * fun y => Lib.Gaussian.wave R y / ((R : ℂ) * Complex.I)) :=
    hvi.mul_bdd hm.aestronglyMeasurable (Filter.Eventually.of_forall hbd)
  rw [integral_mul_deriv_eq_deriv_mul_of_integrable (fun x _ => hv x) (fun x _ => hw x) h1 h2 h3]
  congr 1
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only
  ring

/-- **Five integrations by parts on `ℝ`.** -/
theorem ibp_line (R : ℝ) (hR : R ≠ 0) (u : ℝ → ℂ) (hu : ContDiff ℝ 5 u)
    (hi : ∀ j ≤ 5, Integrable (iteratedDeriv j u)) :
    ‖∫ x, u x * Lib.Gaussian.wave R x‖ ≤ (|R| ^ 5)⁻¹ * ∫ x, ‖iteratedDeriv 5 u x‖ := by
  have key : ∀ j ≤ 5, ∫ x, u x * Lib.Gaussian.wave R x =
      (-((R : ℂ) * Complex.I)⁻¹) ^ j * ∫ x, iteratedDeriv j u x * Lib.Gaussian.wave R x := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      have hd : ∀ x, HasDerivAt (iteratedDeriv j u) (iteratedDeriv (j + 1) u x) x := by
        intro x
        rw [iteratedDeriv_succ]
        exact ((hu.differentiable_iteratedDeriv j (by exact_mod_cast (by omega : j < 5)))
          x).hasDerivAt
      rw [ih (by omega), ibp_line_step R hR _ _ hd (hi j (by omega)) (hi (j + 1) hj)]
      ring
  rw [key 5 le_rfl, norm_mul, norm_pow, norm_neg, norm_inv, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs, inv_pow]
  gcongr
  refine (norm_integral_le_integral_norm (fun x => iteratedDeriv 5 u x * Lib.Gaussian.wave R x)).trans
    (le_of_eq ?_)
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp [Lib.Gaussian.norm_wave]

end YMFlow.M1.Maxwell
