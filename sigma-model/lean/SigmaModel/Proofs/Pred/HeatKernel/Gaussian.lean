module

public import SigmaModel.Proofs.Pred.HeatKernel.Equation
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Gaussian integration and polynomial multipliers (P2:L2423)

Bounds uniform down to time zero, for the normalized momentum cube.
-/

public section

namespace SigmaModel.CutHeat

open MeasureTheory Set Bg

@[expose] noncomputable def energy (u : Fin 2 → ℝ) : ℝ := ∑ i, u i ^ 2

theorem gaussian_cube {b : ℝ} (hb : 0 < b) :
    (∫ u in unitMomentumCube, Real.exp (-b * energy u)) ≤ Real.pi / b := by
  let f (x : ℝ) := Real.exp (-b * x^2)
  have h (u : Fin 2 → ℝ) : Real.exp (-b * energy u) = ∏ i, f (u i) := by
    simp only [energy, Finset.mul_sum, Real.exp_sum, f]
  simp_rw [h]
  rw [unitMomentumCube, ← Set.pi_univ_Icc, volume_pi, Measure.restrict_pi_pi,
    integral_fintype_prod_eq_prod (fun (_ : Fin 2) => f), Fin.prod_univ_two, ← pow_two]
  have h₀ : 0 ≤ ∫ x in Icc (-1/2 : ℝ) (1/2), f x :=
    integral_nonneg fun _ => Real.exp_nonneg _
  have h₁ : (∫ x in Icc (-1/2 : ℝ) (1/2), f x) ≤ ∫ x, f x :=
    integral_mono_measure Measure.restrict_le_self (ae_of_all _ fun _ => Real.exp_nonneg _)
      (integrable_exp_neg_mul_sq hb)
  refine (pow_le_pow_left₀ h₀ h₁ 2).trans_eq ?_
  rw [show (∫ x, f x) = Real.sqrt (Real.pi / b) from integral_gaussian b,
    Real.sq_sqrt (by positivity)]

private theorem energy_nonneg (u : Fin 2 → ℝ) : 0 ≤ energy u :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem energy_cube_le (u : Fin 2 → ℝ) (hu : u ∈ unitMomentumCube) : energy u ≤ 1 := by
  have h (i : Fin 2) : |u i| ≤ 1/2 := by
    apply abs_le.mpr
    constructor
    · convert hu.1 i using 1; norm_num
    · exact hu.2 i
  have hsq (i : Fin 2) : u i ^ 2 ≤ (1/2 : ℝ)^2 := by
    rw [← sq_abs (u i)]
    gcongr
    exact h i
  simp only [energy, Fin.sum_univ_two]
  linarith [hsq 0, hsq 1]

/-- One frequency factor can be absorbed at the cost of one inverse diffusion length. -/
theorem gaussian_linear {b d s : ℝ} (hb : 0 < b) (hd : 0 < d) (hs : 0 ≤ s)
    (u : Fin 2 → ℝ) (i : Fin 2) :
    (2 * Real.pi * |u i| + s) * Real.exp (-b * d * energy u) ≤
      (2 * Real.pi * (1 + b⁻¹) + 1) * ((Real.sqrt d)⁻¹ + s) := by
  let r := Real.sqrt d * |u i|
  have hr : 0 ≤ r := by positivity
  have hsq : r^2 ≤ d * energy u := by
    dsimp [r]
    rw [mul_pow, Real.sq_sqrt hd.le, sq_abs]
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum
      (fun j _ => sq_nonneg (u j)) (Finset.mem_univ i)) hd.le
  have he : Real.exp (-b * d * energy u) ≤ Real.exp (-b * r^2) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left hsq hb.le]
  have hr' : r * Real.exp (-b * r^2) ≤ 1 + b⁻¹ := by
    have hpoly : r ≤ 1 + r^2 := by nlinarith [sq_nonneg (r - 1)]
    have h₁ : Real.exp (-b * r^2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg hb.le (sq_nonneg r)])
    have h₂ : r^2 * Real.exp (-b * r^2) ≤ b⁻¹ := by
      rw [show -b * r^2 = -(b*r^2) by ring, Real.exp_neg]
      rw [← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      have hh : b * r^2 ≤ Real.exp (b*r^2) := by linarith [Real.add_one_le_exp (b*r^2)]
      exact (le_inv_mul_iff₀ hb).mpr hh
    calc
      _ ≤ (1 + r^2) * Real.exp (-b*r^2) :=
        mul_le_mul_of_nonneg_right hpoly (Real.exp_nonneg _)
      _ ≤ _ := by rw [add_mul, one_mul]; linarith
  have hsmall : |u i| * Real.exp (-b*d*energy u) ≤ (Real.sqrt d)⁻¹ * (1 + b⁻¹) := by
    have h := (mul_le_mul_of_nonneg_left he hr).trans hr'
    apply (le_inv_mul_iff₀ (Real.sqrt_pos.mpr hd)).mpr
    simpa [r, mul_assoc] using h
  have hE : Real.exp (-b*d*energy u) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by
      simpa only [neg_mul] using neg_nonpos.mpr
        (mul_nonneg (mul_nonneg hb.le hd.le) (energy_nonneg u)))
  rw [add_mul, mul_assoc]
  have hπ := mul_le_mul_of_nonneg_left hsmall (show 0 ≤ 2 * Real.pi by positivity)
  have hss := mul_le_mul_of_nonneg_left hE hs
  rw [mul_one] at hss
  have h := add_le_add hπ hss
  refine h.trans ?_
  have hK : 0 ≤ 2 * Real.pi * (1 + b⁻¹) := by positivity
  nlinarith [mul_nonneg hK hs, inv_nonneg.mpr (Real.sqrt_nonneg d)]

end SigmaModel.CutHeat
