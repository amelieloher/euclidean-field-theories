module

public import Phi44Eps.Statements.Foundations.FndA.LocalLimit
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The Riesz kernel as an integral of heat kernels

The target is `rieszKernelHeat` (paper, lines 3864–3867). The substitution `t = 1/u` turns the integral over the heat times into an integral of the Gamma function. The two
lemmas in the namespace `Riesz` hold for every exponent `s < 3/2` in place of `α/2`; `Riesz.Fourier` uses them.
-/

public section

open MeasureTheory Set

namespace Phi44Eps.Proofs

namespace Riesz

/-- The integrand after the substitution `t = 1/u`. -/
private theorem heat_eq {s r t : ℝ} (ht : 0 < t) :
    t ^ (s - 1) * ((4 * Real.pi * t) ^ (-(3 / 2 : ℝ)) * Real.exp (-(r ^ 2 / (4 * t)))) =
      (4 * Real.pi) ^ (-(3 / 2 : ℝ)) *
        ((|(-1 : ℝ)| * t ^ ((-1 : ℝ) - 1)) • ((t ^ (-1 : ℝ)) ^ ((3 / 2 - s) - 1) * Real.exp (-(r ^ 2 / 4 * t ^ (-1 : ℝ))))) := by
  have h1 : t ^ (s - 1) * t ^ (-(3 / 2 : ℝ)) = t ^ ((-1 : ℝ) - 1) * (t ^ (-1 : ℝ)) ^ ((3 / 2 - s) - 1) := by
    rw [← Real.rpow_mul ht.le, ← Real.rpow_add ht, ← Real.rpow_add ht]
    congr 1
    ring
  have h2 : r ^ 2 / (4 * t) = r ^ 2 / 4 * t ^ (-1 : ℝ) := by
    rw [Real.rpow_neg_one]
    field_simp
  rw [Real.mul_rpow (by positivity) ht.le, h2, abs_neg, abs_one, one_mul, smul_eq_mul]
  linear_combination ((4 * Real.pi) ^ (-(3 / 2 : ℝ)) * Real.exp (-(r ^ 2 / 4 * t ^ (-1 : ℝ)))) * h1

/-- The integral over the heat times converges. -/
theorem integrableOn_heat {s r : ℝ} (hs : s < 3 / 2) (hr : 0 < r) :
    IntegrableOn (fun t : ℝ => t ^ (s - 1) * ((4 * Real.pi * t) ^ (-(3 / 2 : ℝ)) * Real.exp (-(r ^ 2 / (4 * t))))) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := (3 / 2 - s) - 1) (p := 1) (b := r ^ 2 / 4) (by linarith) one_pos (by positivity)
  simp only [Real.rpow_one, neg_mul] at h
  refine IntegrableOn.congr_fun (Integrable.const_mul ((integrableOn_Ioi_comp_rpow_iff _ (p := -1) (by norm_num)).2 h) ((4 * Real.pi) ^ (-(3 / 2 : ℝ))))
    (fun t ht => ?_) measurableSet_Ioi
  exact (heat_eq ht).symm

/-- The value of the integral over the heat times. -/
theorem integral_heat {s r : ℝ} (hs : s < 3 / 2) (hr : 0 < r) :
    ∫ t in Ioi (0 : ℝ), t ^ (s - 1) * ((4 * Real.pi * t) ^ (-(3 / 2 : ℝ)) * Real.exp (-(r ^ 2 / (4 * t)))) =
      Real.Gamma (3 / 2 - s) / (4 ^ s * Real.pi ^ (3 / 2 : ℝ)) * r ^ (2 * s - 3) := by
  have hp := Real.pi_pos
  rw [setIntegral_congr_fun measurableSet_Ioi fun t ht => heat_eq (s := s) (r := r) ht, integral_const_mul,
    integral_comp_rpow_Ioi (fun u : ℝ => u ^ ((3 / 2 - s) - 1) * Real.exp (-(r ^ 2 / 4 * u))) (by norm_num),
    Real.integral_rpow_mul_exp_neg_mul_Ioi (by linarith) (by positivity)]
  have h1 : (1 / (r ^ 2 / 4)) ^ (3 / 2 - s) = 4 ^ (3 / 2 - s) * r ^ (2 * s - 3) := by
    rw [one_div_div, Real.div_rpow (by norm_num) (by positivity), ← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le, div_eq_mul_inv,
      ← Real.rpow_neg hr.le]
    congr 2
    push_cast
    ring
  rw [h1, Real.mul_rpow (by norm_num) hp.le, Real.rpow_sub (by norm_num), Real.rpow_neg (by norm_num), Real.rpow_neg hp.le]
  have h4 : (4 : ℝ) ^ (3 / 2 : ℝ) ≠ 0 := by positivity
  field_simp

end Riesz

theorem rieszKernelHeat : RieszKernelHeat.Stmt := by
  intro ε h0 h1 x hx
  have hs : alphaExp ε / 2 < 3 / 2 := by unfold alphaExp; linarith
  have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
  refine ⟨Riesz.integrableOn_heat hs hr, ?_⟩
  rw [Riesz.integral_heat hs hr, rieszKernel]
  have h4 : (4 : ℝ) ^ (alphaExp ε / 2) = 2 ^ alphaExp ε := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    congr 1
    ring
  rw [h4, show (3 - alphaExp ε) / 2 = 3 / 2 - alphaExp ε / 2 by ring, show 2 * (alphaExp ε / 2) - 3 = alphaExp ε - 3 by ring]
  simp only [div_eq_mul_inv, mul_inv]
  ring

end Phi44Eps.Proofs
