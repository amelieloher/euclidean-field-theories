module

public import SigmaModel.Proofs.Exp.TransferBound.DensityLaw
import Mathlib.Analysis.Matrix.Order

/-!
# Positivity of a sufficiently accurate finite covariance cutoff, L2219–L2238

The inverse precision has a lower spectral bound. The quadratic error
from perturbing each covariance entry is controlled by that entry error
times the number of sites.
-/

public section

namespace SigmaModel.DriftTorusMatch

open Matrix

/-- Entrywise perturbations of a finite matrix control its quadratic form. -/
theorem matrix_quad_bound {X : Type} [Fintype X] (A : Matrix X X ℝ) (δ : ℝ)
    (hδ : 0 ≤ δ) (hA : ∀ x y, |A x y| ≤ δ) (v : X → ℝ) :
    |v ⬝ᵥ (A *ᵥ v)| ≤ δ * Fintype.card X * ∑ x, v x ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ x : X, ∑ y : X, δ * (v x ^ 2 + v y ^ 2) / 2 := by
      apply Finset.sum_le_sum
      intro x _
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      apply Finset.sum_le_sum
      intro y _
      rw [abs_mul, abs_mul]
      have h₁ : |v x| * (|A x y| * |v y|) ≤ δ * (|v x| * |v y|) := by
        calc
          _ ≤ |v x| * (δ * |v y|) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (hA x y) (abs_nonneg _)) (abs_nonneg _)
          _ = _ := by ring
      have h₂ : 2 * (|v x| * |v y|) ≤ v x ^ 2 + v y ^ 2 := by
        nlinarith [sq_nonneg (|v x| - |v y|), sq_abs (v x), sq_abs (v y)]
      exact h₁.trans (by nlinarith [mul_le_mul_of_nonneg_left h₂ hδ])
    _ = _ := by
      simp only [mul_add, add_div, Finset.sum_add_distrib, ← Finset.sum_mul,
        ← Finset.sum_div, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
      ring

/-- Positive definite precision supplies an explicit admissible accuracy
for a symmetric covariance approximation. -/
theorem covariance_perturbation_posSemidef {X : Type} [Fintype X] [DecidableEq X]
    (H : Matrix X X ℝ) (hH : H.PosDef) (A : Matrix X X ℝ) (hA : A.IsHermitian)
    {M δ : ℝ} (hM : 0 < M) (hδ : 0 ≤ δ) (hentry : ∀ x y, |H x y| ≤ M)
    (happrox : ∀ x y, |A x y - H⁻¹ x y| ≤ δ)
    (hsmall : δ * Fintype.card X ≤ (M * (1 + Fintype.card X : ℝ))⁻¹) :
    A.PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hA, fun v => ?_⟩
  have hl := DensityTransferBound.inverse_quadratic_lower H hH M hM hentry v
  have he := matrix_quad_bound (A-H⁻¹) δ hδ happrox v
  rw [Matrix.sub_mulVec, dotProduct_sub] at he
  have hsum : 0 ≤ ∑ i, v i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg (v i)
  have hh := mul_le_mul_of_nonneg_right hsmall hsum
  simp only [star_trivial]
  linarith [(abs_le.mp he).1]

end SigmaModel.DriftTorusMatch
