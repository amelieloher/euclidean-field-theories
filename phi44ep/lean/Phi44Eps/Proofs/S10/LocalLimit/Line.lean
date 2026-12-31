module

public import Phi44Eps.Proofs.Foundations.HeatLine.Fourier
import Phi44Eps.Proofs.S10.LocalLimit.Symbol
import Phi44Eps.Proofs.Foundations.HeatLine.Gaussian
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# The one-dimensional local limit bound

Shift the lattice and Gaussian Fourier integrals by the same height, with the
sign of the site. Estimate their difference inside the Brillouin interval and
the Gaussian tail outside it. This gives the pointwise estimate needed at paper
lines 3652 and 3862.
-/

noncomputable section

open Complex MeasureTheory Set

namespace Phi44Eps.Proofs.LocalLimit

open HeatLine

/-- The one-dimensional continuum heat kernel at time equal to the scale squared. -/
@[expose] public def lineGaussian (r x : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * √(Real.pi / r ^ 2) * Real.exp (-(x ^ 2 / (4 * r ^ 2)))

private def phase (n : ℤ) (z : ℂ) : ℂ := cexp (I * n * z)
private def latticeIntegrand (r : ℝ) (n : ℤ) (z : ℂ) : ℂ := phase n z * lineSymbol (r ^ 2) z
private def gaussianIntegrand (r : ℝ) (n : ℤ) (z : ℂ) : ℂ := phase n z * cexp (-(r ^ 2 : ℝ) * z ^ 2)

private theorem norm_phase (n : ℤ) (θ τ : ℝ) :
    ‖phase n ((θ : ℂ) + τ * I)‖ = Real.exp (-(n * τ)) := by
  rw [phase, Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

private theorem lattice_integral_shift (r : ℝ) (n : ℤ) (τ : ℝ) :
    ∫ θ in (-Real.pi)..Real.pi, latticeIntegrand r n ((θ : ℂ) + τ * I) =
      ∫ θ in (-Real.pi)..Real.pi, latticeIntegrand r n θ := by
  have hd : Differentiable ℂ (latticeIntegrand r n) :=
    (by unfold phase; fun_prop : Differentiable ℂ (phase n)).mul (differentiable_lineSymbol _)
  have he (z : ℂ) : phase n (z + 2 * Real.pi) = phase n z := by
    rw [phase, phase, show I * n * (z + 2 * Real.pi) = I * n * z + (n : ℂ) * (2 * Real.pi * I) by ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn (latticeIntegrand r n)
    ((-Real.pi : ℝ) : ℂ) ((Real.pi : ℝ) + τ * I) hd.differentiableOn
  simp only [Complex.ofReal_re, Complex.add_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.I_im, Complex.ofReal_im, mul_one, sub_self, add_zero, Complex.add_im,
    Complex.mul_im, zero_add] at h
  have hside (y : ℝ) :
      latticeIntegrand r n ((-Real.pi : ℝ) + y * I) = latticeIntegrand r n ((Real.pi : ℝ) + y * I) := by
    rw [show (Real.pi : ℂ) + y * I = ((-Real.pi : ℝ) : ℂ) + y * I + 2 * Real.pi by push_cast; ring]
    simp only [latticeIntegrand, he, lineSymbol, Complex.cos_add_two_pi]
  simp only [hside, Complex.ofReal_zero, zero_mul, add_zero] at h
  linear_combination (exp := 1) -h

private theorem gaussian_integrand_quadratic (r : ℝ) (n : ℤ) (τ θ : ℝ) :
    gaussianIntegrand r n ((θ : ℂ) + τ * I) =
      cexp (-(r ^ 2 : ℝ) * (θ : ℂ) ^ 2 + (I * (n - 2 * (r ^ 2 : ℝ) * τ)) * θ +
        ((r ^ 2 * τ ^ 2 - n * τ : ℝ) : ℂ)) := by
  rw [gaussianIntegrand, phase, ← Complex.exp_add]
  congr 1
  push_cast
  linear_combination ((n : ℂ) * (τ : ℂ) - (r : ℂ) ^ 2 * (τ : ℂ) ^ 2) * Complex.I_sq

private theorem integral_gaussian_shift {r : ℝ} (hr : 0 < r) (n : ℤ) (τ : ℝ) :
    (2 * (Real.pi : ℂ))⁻¹ * (∫ θ : ℝ, gaussianIntegrand r n ((θ : ℂ) + τ * I)) =
      (lineGaussian r n : ℝ) := by
  have hb : (0 : ℝ) < ((r ^ 2 : ℝ) : ℂ).re := by simpa only [ofReal_re] using sq_pos_of_pos hr
  simp_rw [gaussian_integrand_quadratic]
  rw [integral_cexp_quadratic (by simpa only [neg_re, neg_lt_zero] using hb), neg_neg]
  have hexp : ((r ^ 2 * τ ^ 2 - n * τ : ℝ) : ℂ) -
      (I * (n - 2 * (r ^ 2 : ℝ) * τ)) ^ 2 / (4 * -(r ^ 2 : ℝ)) =
      ((-((n : ℝ) ^ 2 / (4 * r ^ 2)) : ℝ) : ℂ) := by
    rw [mul_pow, Complex.I_sq]
    push_cast
    field_simp [show (r : ℂ) ≠ 0 from Complex.ofReal_ne_zero.mpr hr.ne']
    ring
  rw [hexp, ← Complex.ofReal_exp, ← Complex.ofReal_div]
  have hp : ((Real.pi / r ^ 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ) = ((√(Real.pi / r ^ 2) : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
    push_cast
    rfl
  rw [hp, lineGaussian]
  push_cast
  ring

private theorem norm_gaussian_tail {r τ θ : ℝ} (hr : 1 ≤ r) (hτ : |τ| = r⁻¹)
    (hθ : Real.pi ≤ |θ|) (n : ℤ) :
    ‖gaussianIntegrand r n ((θ : ℂ) + τ * I)‖ ≤
      Real.exp (-(n * τ)) * (Real.exp 1 * powConst 4 1 * r⁻¹ ^ 2) *
        Real.exp (-(2 * r ^ 2 / Real.pi ^ 2 * θ ^ 2)) := by
  have hr0 : 0 < r := by linarith
  have hθ1 : 1 ≤ |θ| := by linarith only [Real.pi_gt_three, hθ]
  have hrθ : r ≤ r * |θ| + 1 := by nlinarith only [mul_nonneg hr0.le (sub_nonneg.mpr hθ1)]
  have hs : 1 ≤ r⁻¹ ^ 2 * (r * |θ| + 1) ^ 4 := by
    have h₁ : r ^ 2 ≤ r ^ 4 := by nlinarith only [mul_nonneg (sq_nonneg r) (sub_nonneg.mpr (one_le_pow₀ (n := 2) hr))]
    have h := h₁.trans (pow_le_pow_left₀ hr0.le hrθ 4)
    rw [inv_pow, ← div_eq_inv_mul, le_div_iff₀ (sq_pos_of_pos hr0)]
    simpa using h
  have hp := pow_mul_gaussian_le 4 (a := 1) (t := r ^ 2) zero_le_one (sq_nonneg r) θ
  rw [Real.sqrt_sq hr0.le] at hp
  rw [gaussianIntegrand, norm_mul, norm_phase, Complex.norm_exp, shifted_gaussian_re hr0 hτ,
    sub_eq_add_neg, Real.exp_add 1]
  calc _ ≤ Real.exp (-(n * τ)) * (Real.exp 1 * Real.exp (-(4 * r ^ 2 / Real.pi ^ 2 * θ ^ 2))) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (neg_le_neg (gaussian_rate_le r θ))) (Real.exp_pos _).le) (Real.exp_pos _).le
    _ ≤ Real.exp (-(n * τ)) * (Real.exp 1 * (r⁻¹ ^ 2 * (r * |θ| + 1) ^ 4) *
          Real.exp (-(4 * r ^ 2 / Real.pi ^ 2 * θ ^ 2))) := by
        exact mul_le_mul_of_nonneg_left (by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          exact le_mul_of_one_le_right (Real.exp_pos _).le hs) (Real.exp_pos _).le
    _ = (Real.exp (-(n * τ)) * (Real.exp 1 * r⁻¹ ^ 2)) *
          ((r * |θ| + 1) ^ 4 * Real.exp (-(4 * r ^ 2 / Real.pi ^ 2 * θ ^ 2))) := by ring
    _ ≤ _ := by
      simpa only [mul_assoc, mul_comm, mul_left_comm] using
        mul_le_mul_of_nonneg_left hp
          (show 0 ≤ Real.exp (-(n * τ)) * (Real.exp 1 * r⁻¹ ^ 2) by positivity)

private theorem exists_shift (n : ℤ) {b : ℝ} (hb : 0 ≤ b) :
    ∃ τ : ℝ, |τ| = b ∧ (n : ℝ) * τ = b * |(n : ℝ)| := by
  rcases le_total 0 (n : ℝ) with h | h
  · exact ⟨b, abs_of_nonneg hb, by rw [abs_of_nonneg h, mul_comm]⟩
  · exact ⟨-b, by rw [abs_neg, abs_of_nonneg hb], by rw [abs_of_nonpos h]; ring⟩

/-- The one-dimensional error is of order r⁻³, with exponential spatial decay. -/
public theorem exists_line_error :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 1 ≤ r → ∀ n : ℤ,
      |lineHeatKernel (r ^ 2) n - lineGaussian r n| ≤ C * r⁻¹ ^ 3 * Real.exp (-(|(n : ℝ)| / r)) := by
  let B := (2 * Real.exp (Real.pi + 3) + Real.exp 1) * powConst 4 1
  have hP := powConst_pos 4 1
  have hB : 0 < B := mul_pos (by positivity) hP
  refine ⟨(2 * Real.pi)⁻¹ * (B * √(Real.pi ^ 3 / 2)), by positivity, fun r hr n => ?_⟩
  have hr0 : 0 < r := by linarith
  obtain ⟨τ, hτ, hnτ⟩ := exists_shift n (by positivity : 0 ≤ r⁻¹)
  let A := Ioc (-Real.pi) Real.pi
  let L (θ : ℝ) := latticeIntegrand r n ((θ : ℂ) + τ * I)
  let G (θ : ℝ) := gaussianIntegrand r n ((θ : ℂ) + τ * I)
  have hCL : Continuous L := by unfold L latticeIntegrand phase lineSymbol; fun_prop
  have hL : Integrable (A.indicator L) := by
    rw [integrable_indicator_iff measurableSet_Ioc]
    exact (hCL.intervalIntegrable _ _).1
  have hG : Integrable G := by
    unfold G
    simp_rw [gaussian_integrand_quadratic]
    have hb : (-((r ^ 2 : ℝ) : ℂ)).re < 0 := by
      simpa only [neg_re, ofReal_re, neg_lt_zero] using sq_pos_of_pos hr0
    exact integrable_cexp_quadratic' hb _ _
  have hpt (θ : ℝ) :
      ‖A.indicator L θ - G θ‖ ≤ Real.exp (-(n * τ)) * (B * r⁻¹ ^ 2) *
        Real.exp (-(2 * r ^ 2 / Real.pi ^ 2 * θ ^ 2)) := by
    by_cases h : θ ∈ A
    · rw [indicator_of_mem h]
      unfold L G latticeIntegrand gaussianIntegrand
      rw [← mul_sub, norm_mul, norm_phase]
      refine (mul_le_mul_of_nonneg_left (norm_shifted_symbol_sub hr hτ
        (abs_le.mpr ⟨h.1.le, h.2⟩)) (Real.exp_pos _).le).trans ?_
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (Real.exp_pos _).le) hP.le) (sq_nonneg _)
    · rw [indicator_of_notMem h, zero_sub, norm_neg]
      have hθ : Real.pi ≤ |θ| := by
        by_contra! hθ
        exact h ⟨(abs_lt.mp hθ).1, (abs_lt.mp hθ).2.le⟩
      refine (norm_gaussian_tail hr hτ hθ n).trans ?_
      dsimp only [B]
      gcongr
      linarith only [Real.exp_pos (Real.pi + 3)]
  have hi := norm_integral_le_of_norm_le
    ((integrable_gaussian_half (sq_pos_of_pos hr0)).const_mul (Real.exp (-(n * τ)) * (B * r⁻¹ ^ 2)))
    (Filter.Eventually.of_forall hpt)
  rw [integral_sub hL hG, integral_indicator measurableSet_Ioc, integral_const_mul,
    integral_gaussian_half (sq_pos_of_pos hr0), Real.sqrt_sq hr0.le] at hi
  have hlat : ((lineHeatKernel (r ^ 2) n : ℝ) : ℂ) =
      (2 * (Real.pi : ℂ))⁻¹ * ∫ θ in A, L θ := by
    rw [lineHeatKernel_complex]
    change (2 * (Real.pi : ℂ))⁻¹ * (∫ θ in (-Real.pi)..Real.pi, latticeIntegrand r n θ) = _
    rw [← lattice_integral_shift r n τ]
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  change ‖(∫ θ in A, L θ) - ∫ θ, G θ‖ ≤ _ at hi
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, hlat, ← integral_gaussian_shift hr0 n τ,
    ← mul_sub, norm_mul, norm_inv, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  norm_num only [Complex.norm_ofNat]
  refine (mul_le_mul_of_nonneg_left hi (by positivity)).trans_eq ?_
  rw [hnτ, inv_mul_eq_div]
  ring_nf

end Phi44Eps.Proofs.LocalLimit
