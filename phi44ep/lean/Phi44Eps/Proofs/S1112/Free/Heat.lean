module

public import Phi44Eps.Defs.Core.Kernels
import Phi44Eps.Proofs.Foundations.Riesz.HeatForm
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The heat kernel of `ℝ³`

`heat u x = (4πu)^{-3/2} e^{-|x|²/(4u)}`, its two Fourier formulas and its bounds away from `x = 0`. At `u = 0` the literal formula has the value `0`.
-/

public section

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology

namespace Phi44Eps.Proofs.FreeField

/-- The heat kernel at the time `u`. -/
@[expose] noncomputable def heat (u : ℝ) (x : Space) : ℝ := (4 * Real.pi * u) ^ (-(3 / 2 : ℝ)) * Real.exp (-(‖x‖ ^ 2 / (4 * u)))

theorem measurable_heat : Measurable fun p : ℝ × Space => heat p.1 p.2 := by unfold heat; fun_prop

theorem heat_nonneg {u : ℝ} (hu : 0 ≤ u) (x : Space) : 0 ≤ heat u x :=
  mul_nonneg (Real.rpow_nonneg (by have := Real.pi_pos; positivity) _) (Real.exp_pos _).le

theorem heat_pos {u : ℝ} (hu : 0 < u) (x : Space) : 0 < heat u x :=
  mul_pos (Real.rpow_pos_of_pos (by have := Real.pi_pos; positivity) _) (Real.exp_pos _)

theorem continuous_heat (u : ℝ) : Continuous (heat u) := by unfold heat; fun_prop

theorem continuousAt_heat {u : ℝ} (hu : 0 < u) (x : Space) : ContinuousAt (fun v => heat v x) u := by
  have h1 : 4 * Real.pi * u ≠ 0 := by have := Real.pi_pos; positivity
  have h2 : 4 * u ≠ 0 := by positivity
  unfold heat
  exact (ContinuousAt.rpow_const (by fun_prop) (Or.inl h1)).mul (Real.continuous_exp.continuousAt.comp (ContinuousAt.neg (ContinuousAt.div (by fun_prop) (by fun_prop) h2)))

theorem integrable_gauss {b : ℝ} (hb : 0 < b) : Integrable fun q : Space => Real.exp (-(b * ‖q‖ ^ 2)) := Riesz.integrable_gauss hb

/-- The integral of a Gaussian against a cosine. -/
theorem integral_gauss_cos {b : ℝ} (hb : 0 < b) (x : Space) :
    ∫ q : Space, Real.exp (-(b * ‖q‖ ^ 2)) * Real.cos ⟪q, x⟫ = (Real.pi / b) ^ (3 / 2 : ℝ) * Real.exp (-(‖x‖ ^ 2 / (4 * b))) := by
  have hp := Real.pi_pos
  have h := congrArg Complex.re (GaussianFourier.integral_cexp_neg_mul_sq_norm_add (b := (b : ℂ)) (by rwa [Complex.ofReal_re]) Complex.I x)
  have hi : Integrable fun q : Space => Complex.exp (-(b : ℂ) * ‖q‖ ^ 2 + Complex.I * ⟪x, q⟫) :=
    GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (by rwa [Complex.ofReal_re]) _ _
  have h1 : ((Real.pi : ℂ) / (b : ℂ)) ^ (Module.finrank ℝ Space / 2 : ℂ) = (((Real.pi / b) ^ (3 / 2 : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_div, Complex.ofReal_cpow (by positivity)]
    congr 1
    simp
  have h2 : Complex.I ^ 2 * (‖x‖ : ℂ) ^ 2 / (4 * (b : ℂ)) = ((-(‖x‖ ^ 2 / (4 * b)) : ℝ) : ℂ) := by
    push_cast
    rw [Complex.I_sq]
    ring
  rw [h1, h2, ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_re] at h
  rw [← h]
  change _ = Complex.reCLM _
  rw [← Complex.reCLM.integral_comp_comm hi]
  refine integral_congr_ae (.of_forall fun q => ?_)
  have h3 : -(b : ℂ) * (‖q‖ : ℂ) ^ 2 + Complex.I * (⟪x, q⟫ : ℂ) = ((-(b * ‖q‖ ^ 2) : ℝ) : ℂ) + ((⟪q, x⟫ : ℝ) : ℂ) * Complex.I := by
    rw [real_inner_comm]
    push_cast
    ring
  change _ = (Complex.exp _).re
  rw [h3, Complex.exp_add, ← Complex.ofReal_exp, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

/-- Fourier inversion for the heat kernel. -/
theorem heat_eq {u : ℝ} (hu : 0 < u) (x : Space) :
    heat u x = (2 * Real.pi)⁻¹ ^ 3 * ∫ q : Space, Real.exp (-(u * ‖q‖ ^ 2)) * Real.cos ⟪q, x⟫ := by
  have hp := Real.pi_pos
  rw [integral_gauss_cos hu, heat, ← mul_assoc]
  congr 1
  have h1 : (2 * Real.pi)⁻¹ ^ 3 = ((4 * Real.pi ^ 2) ^ (3 / 2 : ℝ))⁻¹ := by
    rw [show 4 * Real.pi ^ 2 = (2 * Real.pi) ^ (2 : ℝ) by rw [Real.rpow_two]; ring, ← Real.rpow_mul (by positivity),
      show (2 : ℝ) * (3 / 2) = (3 : ℕ) by norm_num, Real.rpow_natCast, inv_pow]
  rw [h1, ← Real.inv_rpow (by positivity), ← Real.mul_rpow (by positivity) (by positivity), Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity)]
  congr 1
  field_simp

private theorem heat_eq_gauss (u : ℝ) (x : Space) : heat u x = (4 * Real.pi * u) ^ (-(3 / 2 : ℝ)) * Real.exp (-((4 * u)⁻¹ * ‖x‖ ^ 2)) := by
  rw [heat, div_eq_inv_mul (‖x‖ ^ 2)]

theorem integrable_heat {u : ℝ} (hu : 0 < u) : Integrable (heat u) := by
  have h := (integrable_gauss (b := (4 * u)⁻¹) (by positivity)).const_mul ((4 * Real.pi * u) ^ (-(3 / 2 : ℝ)))
  exact h.congr (.of_forall fun x => (heat_eq_gauss u x).symm)

theorem integral_heat_cos {u : ℝ} (hu : 0 < u) (q : Space) : ∫ x, heat u x * Real.cos ⟪q, x⟫ = Real.exp (-(u * ‖q‖ ^ 2)) := by
  have hp := Real.pi_pos
  simp_rw [heat_eq_gauss, mul_assoc ((4 * Real.pi * u) ^ (-(3 / 2 : ℝ))), real_inner_comm _ q]
  rw [integral_const_mul, integral_gauss_cos (by positivity), ← mul_assoc, Real.rpow_neg (by positivity), show Real.pi / (4 * u)⁻¹ = 4 * Real.pi * u by field_simp,
    inv_mul_cancel₀ (by positivity), one_mul]
  congr 2
  field_simp

theorem integral_heat_one {u : ℝ} (hu : 0 < u) : ∫ x, heat u x = 1 := by simpa using integral_heat_cos hu 0

/-- Away from `x = 0` the heat kernel is bounded in `u`. -/
theorem heat_le_const {u ρ : ℝ} (hu : 0 ≤ u) (hρ : 0 < ρ) {x : Space} (hx : ρ ≤ ‖x‖) : heat u x ≤ 2 * (Real.pi * ρ ^ 2) ^ (-(3 / 2 : ℝ)) := by
  have hp := Real.pi_pos
  rcases hu.eq_or_lt with rfl | hu
  · rw [heat, mul_zero, Real.zero_rpow (by norm_num), zero_mul]
    positivity
  have hy : 0 < ρ ^ 2 / (4 * u) := by positivity
  have h1 : (4 * Real.pi * u) ^ (-(3 / 2 : ℝ)) = (Real.pi * ρ ^ 2) ^ (-(3 / 2 : ℝ)) * (ρ ^ 2 / (4 * u)) ^ (3 / 2 : ℝ) := by
    rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), ← Real.inv_rpow (by positivity),
      ← Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    field_simp
  have h2 : Real.exp (-(‖x‖ ^ 2 / (4 * u))) ≤ Real.exp (-(ρ ^ 2 / (4 * u))) := by gcongr
  have h3 : (ρ ^ 2 / (4 * u)) ^ (3 / 2 : ℝ) * Real.exp (-(ρ ^ 2 / (4 * u))) ≤ 2 := by
    generalize ρ ^ 2 / (4 * u) = y at hy ⊢
    have h4 : y ^ (3 / 2 : ℝ) ≤ 1 + y ^ 2 := by
      rcases le_total y 1 with h | h
      · exact (Real.rpow_le_one hy.le h (by norm_num)).trans (by nlinarith)
      · refine (Real.rpow_le_rpow_of_exponent_le h (show (3 / 2 : ℝ) ≤ 2 by norm_num)).trans ?_
        rw [Real.rpow_two]
        linarith
    have h5 := Real.quadratic_le_exp_of_nonneg hy.le
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    nlinarith
  calc heat u x ≤ (4 * Real.pi * u) ^ (-(3 / 2 : ℝ)) * Real.exp (-(ρ ^ 2 / (4 * u))) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (Real.pi * ρ ^ 2) ^ (-(3 / 2 : ℝ)) * ((ρ ^ 2 / (4 * u)) ^ (3 / 2 : ℝ) * Real.exp (-(ρ ^ 2 / (4 * u)))) := by rw [h1, mul_assoc]
    _ ≤ (Real.pi * ρ ^ 2) ^ (-(3 / 2 : ℝ)) * 2 := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = _ := mul_comm _ _

theorem heat_le_rpow {u : ℝ} (hu : 0 < u) (x : Space) : heat u x ≤ u ^ (-(3 / 2 : ℝ)) := by
  have hp := Real.two_le_pi
  refine (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))).trans ?_
  exact Real.rpow_le_rpow_of_nonpos hu (by nlinarith) (by norm_num)

/-- One bound for all times, away from `x = 0`. -/
theorem exists_heat_le {ρ : ℝ} (hρ : 0 < ρ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, 0 ≤ u → ∀ v : ℝ, u ≤ v → ∀ x : Space, ρ ≤ ‖x‖ → heat v x ≤ C * (1 + u) ^ (-(3 / 2 : ℝ)) := by
  have hp := Real.pi_pos
  have hc : (0 : ℝ) < 2 ^ (3 / 2 : ℝ) := by positivity
  set A : ℝ := 2 * (Real.pi * ρ ^ 2) ^ (-(3 / 2 : ℝ))
  have hA : 0 ≤ A := by positivity
  have h2 : (2 : ℝ) ^ (3 / 2 : ℝ) * 2 ^ (-(3 / 2 : ℝ)) = 1 := by rw [← Real.rpow_add (by norm_num)]; norm_num
  refine ⟨(A + 1) * 2 ^ (3 / 2 : ℝ), by positivity, fun u hu v huv x hx => ?_⟩
  have hv : 0 ≤ v := hu.trans huv
  suffices h : heat v x ≤ (A + 1) * 2 ^ (3 / 2 : ℝ) * (1 + v) ^ (-(3 / 2 : ℝ)) from
    h.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)) (by positivity))
  rcases le_total v 1 with h1 | h1
  · have h3 : (2 : ℝ) ^ (-(3 / 2 : ℝ)) ≤ (1 + v) ^ (-(3 / 2 : ℝ)) := Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)
    calc heat v x ≤ A := heat_le_const hv hρ hx
      _ ≤ (A + 1) * (2 ^ (3 / 2 : ℝ) * 2 ^ (-(3 / 2 : ℝ))) := by rw [h2]; linarith
      _ ≤ (A + 1) * (2 ^ (3 / 2 : ℝ) * (1 + v) ^ (-(3 / 2 : ℝ))) := by gcongr
      _ = _ := (mul_assoc _ _ _).symm
  · have hv0 : 0 < v := by linarith
    have h3 : (2 * v) ^ (-(3 / 2 : ℝ)) ≤ (1 + v) ^ (-(3 / 2 : ℝ)) := Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)
    rw [Real.mul_rpow (by norm_num) hv] at h3
    calc heat v x ≤ v ^ (-(3 / 2 : ℝ)) := heat_le_rpow hv0 x
      _ = 1 * (2 ^ (3 / 2 : ℝ) * (2 ^ (-(3 / 2 : ℝ)) * v ^ (-(3 / 2 : ℝ)))) := by linear_combination (-(v ^ (-(3 / 2 : ℝ)))) * h2
      _ ≤ (A + 1) * (2 ^ (3 / 2 : ℝ) * (1 + v) ^ (-(3 / 2 : ℝ))) := by gcongr; linarith
      _ = _ := (mul_assoc _ _ _).symm

end Phi44Eps.Proofs.FreeField
