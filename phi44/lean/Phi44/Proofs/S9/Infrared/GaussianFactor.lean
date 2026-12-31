module

public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Real Gaussian factorization of the bond kernel -/

public section

open MeasureTheory
open scoped BigOperators

namespace Phi44.Proofs.Infrared

/-- One factor of the real Gaussian representation of a crossing bond. -/
@[expose] noncomputable def gaussianFactor (J u z : ℝ) : ℝ :=
  √(√(2 * J / Real.pi)) * Real.exp (-J * (u - z)^2)

theorem gaussianFactor_nonneg (J u z : ℝ) : 0 ≤ gaussianFactor J u z := by
  unfold gaussianFactor
  positivity

private theorem gaussianFactor_mul_eq {J : ℝ} (u v z : ℝ) :
    gaussianFactor J u z * gaussianFactor J v z =
      (√(2 * J / Real.pi) * Real.exp (-(J / 2) * (u - v)^2)) *
        Real.exp (-(2 * J) * (z + (-(u + v) / 2))^2) := by
  have hr : 0 ≤ √(2 * J / Real.pi) := Real.sqrt_nonneg _
  have hs := Real.mul_self_sqrt hr
  have he : -J * (u - z)^2 + -J * (v - z)^2 =
      -(J / 2) * (u - v)^2 + -(2 * J) * (z + (-(u + v) / 2))^2 := by ring
  unfold gaussianFactor
  rw [mul_mul_mul_comm, hs, ← Real.exp_add, he, Real.exp_add, mul_assoc]

private theorem integrable_gaussianFactor_mul {J : ℝ} (hJ : 0 < J) (u v : ℝ) :
    Integrable (fun z => gaussianFactor J u z * gaussianFactor J v z) volume := by
  simp_rw [gaussianFactor_mul_eq]
  have hg := integrable_exp_neg_mul_sq (b := 2 * J) (by positivity)
  exact (hg.comp_add_right _).const_mul _

private theorem integral_gaussianFactor_mul {J : ℝ} (hJ : 0 < J) (u v : ℝ) :
    (∫ z, gaussianFactor J u z * gaussianFactor J v z) =
      Real.exp (-(J / 2) * (u - v)^2) := by
  simp_rw [gaussianFactor_mul_eq]
  rw [integral_const_mul, integral_add_right_eq_self
    (fun z : ℝ => Real.exp (-(2 * J) * z^2)), integral_gaussian]
  have hp := Real.pi_pos
  have ht : 0 < 2 * J := by positivity
  have hnorm : √(2 * J / Real.pi) * √(Real.pi / (2 * J)) = 1 := by
    rw [← Real.sqrt_mul (by positivity), show 2 * J / Real.pi * (Real.pi / (2 * J)) = 1 by
      field_simp, Real.sqrt_one]
  rw [mul_right_comm, hnorm, one_mul]

/-- Factorization with one independent real coordinate for each crossing label. -/
theorem integral_prod_gaussianFactor_mul {B : Type*} [Fintype B] {J : ℝ} (hJ : 0 < J)
    (u v : B → ℝ) :
    (∫ z : B → ℝ, (∏ b, gaussianFactor J (u b) (z b)) *
        (∏ b, gaussianFactor J (v b) (z b))) =
      Real.exp (-(J / 2) * ∑ b, (u b - v b)^2) := by
  simp_rw [← Finset.prod_mul_distrib]
  rw [integral_fintype_prod_volume_eq_prod
    (fun b z => gaussianFactor J (u b) z * gaussianFactor J (v b) z)]
  simp_rw [integral_gaussianFactor_mul hJ, Finset.mul_sum, Real.exp_sum]

theorem integrable_prod_gaussianFactor_mul {B : Type*} [Fintype B] {J : ℝ} (hJ : 0 < J)
    (u v : B → ℝ) :
    Integrable (fun z : B → ℝ => (∏ b, gaussianFactor J (u b) (z b)) *
      (∏ b, gaussianFactor J (v b) (z b))) volume := by
  simp_rw [← Finset.prod_mul_distrib]
  exact Integrable.fintype_prod (fun b => integrable_gaussianFactor_mul hJ (u b) (v b))

end Phi44.Proofs.Infrared
