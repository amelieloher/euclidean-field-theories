module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Gaussian averages for SpectrumHeatWave

The even Fourier average and its differentiated form in L7486–L7491.
-/

public section

open MeasureTheory

namespace SigmaModel.Bg.SpectrumHeatWave

/-- Gaussian density with variance twice the heat time. -/
@[expose] noncomputable def gaussian (t s : ℝ) : ℝ :=
  Real.exp (-s ^ 2 / (4 * t)) / Real.sqrt (4 * Real.pi * t)

private theorem gaussian_exponent (t s : ℝ) : -s ^ 2 / (4 * t) = -(4 * t)⁻¹ * s ^ 2 := by
  ring

theorem gaussian_nonneg (t s : ℝ) : 0 ≤ gaussian t s := by
  unfold gaussian
  positivity

theorem gaussian_even (t s : ℝ) : gaussian t (-s) = gaussian t s := by
  simp [gaussian]

theorem gaussian_continuous (t : ℝ) : Continuous (gaussian t) := by
  unfold gaussian
  fun_prop

theorem gaussian_integrable {t : ℝ} (ht : 0 < t) : Integrable (gaussian t) := by
  change Integrable (fun s => gaussian t s)
  simp only [gaussian, gaussian_exponent]
  simp only [div_eq_mul_inv]
  exact (integrable_exp_neg_mul_sq (b := (4 * t)⁻¹) (by positivity)).mul_const _

theorem gaussian_moment_integrable {t : ℝ} (ht : 0 < t) :
    Integrable (fun s => s * gaussian t s) := by
  simp only [gaussian, gaussian_exponent]
  simp only [div_eq_mul_inv, ← mul_assoc]
  exact (integrable_mul_exp_neg_mul_sq (b := (4 * t)⁻¹) (by positivity)).mul_const _

private theorem gaussian_deriv (t s : ℝ) :
    HasDerivAt (fun v => (gaussian t v : ℂ)) ((-s / (2 * t) * gaussian t s : ℝ) : ℂ) s := by
  have h := ((((hasDerivAt_id' s).pow 2).neg.div_const (4 * t)).exp).div_const
    (Real.sqrt (4 * Real.pi * t))
  have hd : HasDerivAt (gaussian t) (-s / (2 * t) * gaussian t s) s := by
    refine h.congr_deriv ?_
    simp only [gaussian, Pi.neg_apply, Pi.pow_apply, Nat.reduceSub, pow_one, mul_one]
    ring
  exact hd.ofReal_comp

private theorem gaussian_cos_integral_real {t : ℝ} (ht : 0 < t) (a : ℝ) :
    (∫ s, gaussian t s * Real.cos (s * a)) = Real.exp (-t * a ^ 2) := by
  let b : ℝ := (4 * t)⁻¹
  have hb : 0 < b := by dsimp [b]; positivity
  have hbC : 0 < (b : ℂ).re := by simpa using hb
  have hnorm : (Real.pi / (b : ℂ)) ^ (1 / 2 : ℂ) =
      (Real.sqrt (4 * Real.pi * t) : ℂ) := by
    have h := (fourierIntegral_gaussian hbC 0).symm
    simp only [mul_zero, zero_mul, Complex.exp_zero, one_mul, zero_pow (by decide : 2 ≠ 0),
      neg_zero, zero_div, mul_one] at h
    rw [h]
    have hex (s : ℝ) : Complex.exp (-(b : ℂ) * (s : ℂ) ^ 2) =
        (Real.exp (-b * s ^ 2) : ℂ) := by
      simp only [Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_pow]
    simp_rw [hex]
    rw [integral_complex_ofReal, integral_gaussian]
    congr 2
    dsimp [b]
    rw [div_inv_eq_mul]
    ring
  have harg : -(a : ℂ) ^ 2 / (4 * (b : ℂ)) = ((-t * a ^ 2 : ℝ) : ℂ) := by
    have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    dsimp [b]
    push_cast
    field_simp
  let f (s : ℝ) := Complex.exp (Complex.I * (a : ℂ) * (s : ℂ)) *
    Complex.exp (-(b : ℂ) * (s : ℂ) ^ 2)
  have hfi : Integrable f := by
    refine (integrable_exp_neg_mul_sq hb).mono' (by fun_prop) (.of_forall fun s => ?_)
    simp [f, Complex.norm_exp, ← Complex.ofReal_pow]
  have href (s : ℝ) : (f s).re = Real.exp (-b * s ^ 2) * Real.cos (s * a) := by
    have harg₁ : Complex.I * (a : ℂ) * (s : ℂ) = ((s * a : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    have harg₂ : Complex.exp (-(b : ℂ) * (s : ℂ) ^ 2) = (Real.exp (-b * s ^ 2) : ℂ) := by
      simp only [Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_pow]
    dsimp only [f]
    rw [harg₁, harg₂, mul_comm, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have hform (s : ℝ) : gaussian t s * Real.cos (s * a) =
      (f s).re / Real.sqrt (4 * Real.pi * t) := by
    rw [href, gaussian, gaussian_exponent]
    ring
  have hFourier : (∫ s, f s) = (Real.sqrt (4 * Real.pi * t) : ℂ) *
      (Real.exp (-t * a ^ 2) : ℂ) := by
    rw [Complex.ofReal_exp, ← harg, ← hnorm]
    exact fourierIntegral_gaussian hbC (a : ℂ)
  have hden : Real.sqrt (4 * Real.pi * t) ≠ 0 := by positivity
  simp_rw [hform, div_eq_mul_inv]
  rw [integral_mul_const, show (∫ s, (f s).re) = (∫ s, f s).re from
    Complex.reCLM.integral_comp_comm hfi, hFourier, ← Complex.ofReal_mul, Complex.ofReal_re]
  field_simp

theorem gaussian_cos_integral {t : ℝ} (ht : 0 < t) (a : ℝ) :
    (∫ s, ((gaussian t s * Real.cos (s * a) : ℝ) : ℂ)) = (Real.exp (-t * a ^ 2) : ℂ) := by
  rw [integral_complex_ofReal, gaussian_cos_integral_real ht]

/-- Integration by parts gives the first moment of a Gaussian against a scalar orbit. -/
theorem gaussian_integral_deriv {t : ℝ} {f f' : ℝ → ℂ}
    (hf : ∀ s, HasDerivAt f (f' s) s)
    (h₀ : Integrable (fun s => (gaussian t s : ℂ) * f s))
    (h₁ : Integrable (fun s => ((s * gaussian t s : ℝ) : ℂ) * f s))
    (hd : Integrable (fun s => (gaussian t s : ℂ) * f' s)) :
    (∫ s, (gaussian t s : ℂ) * f' s) =
      ((2 * t : ℝ) : ℂ)⁻¹ * ∫ s, ((s * gaussian t s : ℝ) : ℂ) * f s := by
  have he (s : ℝ) : ((-s / (2 * t) * gaussian t s : ℝ) : ℂ) * f s =
      -((2 * t : ℝ) : ℂ)⁻¹ * (((s * gaussian t s : ℝ) : ℂ) * f s) := by
    push_cast
    ring
  have heq : (fun s => ((-s / (2 * t) * gaussian t s : ℝ) : ℂ) * f s) =
      fun s => -((2 * t : ℝ) : ℂ)⁻¹ * (((s * gaussian t s : ℝ) : ℂ) * f s) :=
    funext he
  have hi : Integrable ((fun s => ((-s / (2 * t) * gaussian t s : ℝ) : ℂ)) * f) := by
    change Integrable (fun s => ((-s / (2 * t) * gaussian t s : ℝ) : ℂ) * f s)
    rw [heq]
    exact h₁.const_mul _
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := fun s => (gaussian t s : ℂ)) (v := f) (v' := f')
    (fun s _ => gaussian_deriv t s) (fun s _ => hf s) hd hi h₀
  rw [heq, integral_const_mul, neg_mul, neg_neg] at h
  exact h

end SigmaModel.Bg.SpectrumHeatWave
