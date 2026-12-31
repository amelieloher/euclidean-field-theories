module

public import SigmaModel.Proofs.Drift.ColourVariance.Polynomials
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# DriftWickDecomposition

The centered first correction splits into orthogonal second and fourth Wick components,
L2537–2542.
-/

public section

open Finset MeasureTheory MvPolynomial
open SigmaModel.Bg SigmaModel.DriftColourVariance

namespace SigmaModel

noncomputable section

namespace DriftColourVariance

variable {d s : ℕ} [NeZero s]

private def siteDot (z : Site s s × Fin d → ℝ) (x y : Site s s) : ℝ :=
  ∑ a, z (x, a) * z (y, a)

omit [NeZero s] in
private theorem siteDot_diag (z : Site s s × Fin d → ℝ) (x : Site s s) :
    siteDot z x x = driftRadiusSq z x := by simp [siteDot, driftRadiusSq, pow_two]

private theorem diagonal_sum (z : Site s s × Fin d → ℝ) (c : ℝ) :
    (∑ x, ∑ y, (if x = y then c else 0) * siteDot z x y) =
      c * ∑ x, driftRadiusSq z x := by
  simp [ite_mul, siteDot_diag, mul_sum]

private theorem quadratic_increment (hs : 3 ≤ s) (z : Site s s × Fin d → ℝ) :
    driftMicroChaos₂ z - driftMicroChaos₂ (d := d) (s := s) 0 =
      (-1 / 2 : ℝ) * ((torusGreen (0 : Site s s) - driftEdgeVariance s / 2) *
        (∑ x, ∑ y, laplaceMatrix s x y * siteDot z x y) +
        ((d : ℝ) - 1) / (s : ℝ) ^ 2 * ∑ x, driftRadiusSq z x) := by
  have h : driftMicroChaos₂ z - driftMicroChaos₂ (d := d) (s := s) 0 =
      ∑ x, ∑ y, ∑ a, (-1 / 2 : ℝ) * quadraticMatrix d s x y * (z (x, a) * z (y, a)) := by
    rw [← eval_chaosTwo hs z, ← eval_chaosTwo hs (0 : Site s s × Fin d → ℝ)]
    simp only [chaosTwo, map_sum, eval_mul, eval_C, quadratic, map_sub, eval_X, Pi.zero_apply,
      zero_mul, zero_sub, ← sum_sub_distrib, ← mul_sub, sub_neg_eq_add, sub_add_cancel,
      sum_sites_colours]
  rw [h]
  calc
    _ = (-1 / 2 : ℝ) * ∑ x, ∑ y, quadraticMatrix d s x y * siteDot z x y := by
      simp only [siteDot, mul_sum]
      exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun a _ =>
        mul_assoc _ _ _
    _ = _ := by
      simp only [quadraticMatrix_apply, add_mul, sum_add_distrib, mul_assoc, ← mul_sum,
        diagonal_sum]

private theorem quartic_entry_increment (z : Site s s × Fin d → ℝ)
    (x y : Site s s) (a b : Fin d) :
    let p := quartic (driftMicroscopicCov d s) (x, a) (x, a) (y, b) (y, b)
    p.eval z - p.eval 0 =
      z (x, a) ^ 2 * z (y, b) ^ 2 -
        torusGreen (0 : Site s s) * (z (x, a) ^ 2 + z (y, b) ^ 2) -
        4 * (if a = b then green s x y * (z (x, a) * z (y, b)) else 0) := by
  dsimp only
  by_cases h : a = b
  · subst b
    simp [quartic, driftMicroscopicCov, green]
    ring
  · simp [quartic, driftMicroscopicCov, h]
    ring

private theorem quartic_colour_sum (z : Site s s × Fin d → ℝ) (x y : Site s s) :
    (∑ a : Fin d, ∑ b : Fin d,
      (let p := quartic (driftMicroscopicCov d s) (x, a) (x, a) (y, b) (y, b)
       p.eval z - p.eval 0)) =
      driftRadiusSq z x * driftRadiusSq z y -
        (d : ℝ) * torusGreen (0 : Site s s) * (driftRadiusSq z x + driftRadiusSq z y) -
        4 * green s x y * siteDot z x y := by
  simp_rw [quartic_entry_increment, sum_sub_distrib, ← mul_sum]
  have h₁ : (∑ a : Fin d, ∑ b : Fin d, (z (x, a) ^ 2 + z (y, b) ^ 2)) =
      (d : ℝ) * (driftRadiusSq z x + driftRadiusSq z y) := by
    simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← mul_sum, driftRadiusSq, mul_add]
  simp only [h₁, ← sum_mul, driftRadiusSq, siteDot, sum_ite_eq, mem_univ, ite_true, ← mul_sum]
  ring

private theorem laplace_radius_sum (z : Site s s × Fin d → ℝ) :
    (∑ x, ∑ y, laplaceMatrix s x y * (driftRadiusSq z x + driftRadiusSq z y)) = 0 := by
  simp_rw [mul_add, sum_add_distrib, ← sum_mul, laplaceMatrix_row_sum, zero_mul, sum_const_zero,
    zero_add]
  rw [sum_comm]
  simp_rw [← sum_mul, laplaceMatrix_col_sum, zero_mul, sum_const_zero]

private theorem weighted_green_sum (z : Site s s × Fin d → ℝ) :
    (∑ x, ∑ y, (laplaceMatrix s x y * green s x y) * siteDot z x y) =
      (torusGreen (0 : Site s s) - driftEdgeVariance s / 2) *
        (∑ x, ∑ y, laplaceMatrix s x y * siteDot z x y) +
      (1 - ((s : ℝ) ^ 2)⁻¹) * ∑ x, driftRadiusSq z x := by
  simp_rw [laplaceMatrix_mul_green_entry, add_mul, sum_add_distrib,
    mul_assoc, ← mul_sum, diagonal_sum]

private theorem quartic_increment (hs : 3 ≤ s) (z : Site s s × Fin d → ℝ) :
    driftMicroChaos₄ z - driftMicroChaos₄ (d := d) (s := s) 0 =
      (-1 / 8 : ℝ) * ((∑ x, ∑ i : Fin 2,
          (driftRadiusSq z x - driftRadiusSq z (x + step s s i)) ^ 2) -
        4 * ((torusGreen (0 : Site s s) - driftEdgeVariance s / 2) *
          (∑ x, ∑ y, laplaceMatrix s x y * siteDot z x y) +
        (1 - ((s : ℝ) ^ 2)⁻¹) * ∑ x, driftRadiusSq z x)) := by
  let W (x y : Site s s) (a b : Fin d) :=
    quartic (driftMicroscopicCov d s) (x, a) (x, a) (y, b) (y, b)
  have h : driftMicroChaos₄ z - driftMicroChaos₄ (d := d) (s := s) 0 =
      ∑ x, ∑ y, ∑ a, ∑ b,
        (-1 / 8 : ℝ) * laplaceMatrix s x y * ((W x y a b).eval z - (W x y a b).eval 0) := by
    rw [← eval_chaosFour hs z, ← eval_chaosFour hs (0 : Site s s × Fin d → ℝ)]
    simp only [chaosFour, map_sum, eval_mul, eval_C, ← sum_sub_distrib, ← mul_sub,
      sum_sites_colours, Fintype.sum_prod_type (α₁ := Fin d) (α₂ := Fin d), W]
  rw [h]
  calc
    _ = (-1 / 8 : ℝ) * ∑ x, ∑ y, laplaceMatrix s x y *
        (∑ a, ∑ b, ((W x y a b).eval z - (W x y a b).eval 0)) := by
      simp only [mul_sum]
      exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun a _ =>
        sum_congr rfl fun b _ => mul_assoc _ _ _
    _ = _ := by
      have hW (x y : Site s s) :
          (∑ a, ∑ b, ((W x y a b).eval z - (W x y a b).eval 0)) =
            driftRadiusSq z x * driftRadiusSq z y -
              (d : ℝ) * torusGreen (0 : Site s s) * (driftRadiusSq z x + driftRadiusSq z y) -
              4 * green s x y * siteDot z x y := quartic_colour_sum z x y
      simp only [hW]
      simp only [mul_sub, sum_sub_distrib]
      rw [radius_energy_matrix, ← weighted_green_sum]
      have h₁ (x y : Site s s) :
          laplaceMatrix s x y * ((d : ℝ) * torusGreen (0 : Site s s) *
            (driftRadiusSq z x + driftRadiusSq z y)) =
          ((d : ℝ) * torusGreen (0 : Site s s)) *
            (laplaceMatrix s x y * (driftRadiusSq z x + driftRadiusSq z y)) := by ring
      have h₂ (x y : Site s s) :
          laplaceMatrix s x y * (4 * green s x y * siteDot z x y) =
            4 * ((laplaceMatrix s x y * green s x y) * siteDot z x y) := by ring
      simp only [h₁, h₂, ← mul_sum, laplace_radius_sum, mul_zero, sub_zero]

private theorem firstCorrection_eq (hs : 3 ≤ s) (z : Site s s × Fin d → ℝ) :
    driftMicroL₁ z =
      driftMicroChaos₂ z + driftMicroChaos₄ z -
        (driftMicroChaos₂ (d := d) (s := s) 0 + driftMicroChaos₄ (d := d) (s := s) 0) := by
  have h₂ := quadratic_increment hs z
  have h₄ := quartic_increment hs z
  rw [driftMicroL₁]
  have hn : (s : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne s
  calc
    _ = (driftMicroChaos₂ z - driftMicroChaos₂ (d := d) (s := s) 0) +
        (driftMicroChaos₄ z - driftMicroChaos₄ (d := d) (s := s) 0) := by
      rw [h₂, h₄]
      field_simp
      ring
    _ = _ := by ring

end DriftColourVariance

theorem DriftWickDecomposition.proof : DriftWickDecomposition.Stmt := by
  intro d s _ _ hs μ
  let S := driftMicroscopicCov d s
  let p := chaosTwo d s
  let q := chaosFour d s
  let : IsProbabilityMeasure μ := by
    change IsProbabilityMeasure (gaussianCoords 0 S)
    infer_instance
  have hS := microscopicCov_posSemidef d hs
  have hp : Integrable (fun z => driftMicroChaos₂ z) μ := by
    simpa only [μ, S, driftMicroscopicGaussian, p, eval_chaosTwo hs]
      using WickStep.integrableEval S p
  have hq : Integrable (fun z => driftMicroChaos₄ z) μ := by
    simpa only [μ, S, driftMicroscopicGaussian, q, eval_chaosFour hs]
      using WickStep.integrableEval S q
  have hpq : Integrable (fun z => driftMicroChaos₂ z + driftMicroChaos₄ z) μ := hp.add hq
  have hp' : (∫ z, driftMicroChaos₂ z ∂μ) = 0 := by
    have h : expectation S p = 0 := by
      simp only [p, chaosTwo, map_sum, expectation_C_mul, S, expectation_quadratic _ hS,
        mul_zero, sum_const_zero]
    simpa only [μ, S, driftMicroscopicGaussian, expectation_apply, p, eval_chaosTwo hs] using h
  have hq' : (∫ z, driftMicroChaos₄ z ∂μ) = 0 := by
    have h : expectation S q = 0 := by
      simp only [q, chaosFour, map_sum, expectation_C_mul, S, expectation_quartic _ hS,
        mul_zero, sum_const_zero]
    simpa only [μ, S, driftMicroscopicGaussian, expectation_apply, q, eval_chaosFour hs] using h
  have hA : driftMicroA d s =
      -(driftMicroChaos₂ (d := d) (s := s) 0 + driftMicroChaos₄ (d := d) (s := s) 0) := by
    unfold driftMicroA
    change (∫ z, driftMicroL₁ z ∂μ) = _
    simp_rw [firstCorrection_eq hs]
    rw [integral_sub hpq (integrable_const _), integral_add hp hq, hp', hq']
    simp
  refine ⟨fun z => ?_, ?_, ?_, ?_, ?_⟩
  · rw [firstCorrection_eq hs, hA]
    ring
  · simpa only [μ, S, driftMicroscopicGaussian, p, pow_two, eval_mul, eval_chaosTwo hs]
      using WickStep.integrableEval S (p * p)
  · simpa only [μ, S, driftMicroscopicGaussian, q, pow_two, eval_mul, eval_chaosFour hs]
      using WickStep.integrableEval S (q * q)
  · simpa only [μ, S, driftMicroscopicGaussian, p, q, eval_mul, eval_chaosTwo hs, eval_chaosFour hs]
      using WickStep.integrableEval S (p * q)
  · have h : expectation S (p * q) = 0 := by
      simp only [p, q, chaosTwo, chaosFour, expectation_sum_mul_sum, S,
        expectation_quadratic_quartic _ hS, mul_zero, sum_const_zero]
    simpa only [μ, S, driftMicroscopicGaussian, expectation_apply, p, q, eval_mul,
      eval_chaosTwo hs, eval_chaosFour hs]
      using h

end

end SigmaModel
