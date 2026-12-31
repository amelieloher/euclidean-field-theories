module

public import SigmaModel.Statements.Bg.Gauss2.PinnedGaussian
import SigmaModel.Proofs.Bg.Gauss.Measure.Quadratic
import Mathlib.Analysis.Matrix.Order

/-!
# Pinned Gaussian integral

The normalization for independent tangent coordinates in L3174–3177 and L3191–3194.
-/

public section

open Matrix MeasureTheory Finset
open scoped Matrix Kronecker

namespace SigmaModel.Bg

private theorem quadratic_kronecker_one {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] (A : Matrix α α ℝ) (z : α × β → ℝ) :
    z ⬝ᵥ ((A ⊗ₖ (1 : Matrix β β ℝ)) *ᵥ z) =
      ∑ j : β, (fun x => z (x, j)) ⬝ᵥ (A *ᵥ fun x => z (x, j)) := by
  have hmul (i : α) (j : β) :
      ((A ⊗ₖ (1 : Matrix β β ℝ)) *ᵥ z) (i, j) =
        ∑ x : α, A i x * z (x, j) := by
    rw [mulVec, dotProduct, Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => ?_
    simp [one_apply, mul_ite, ite_mul, eq_comm (a := j)]
  rw [dotProduct, Fintype.sum_prod_type, sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by rw [hmul]; rfl

theorem PinnedGaussianIntegral.proof : PinnedGaussianIntegral.Stmt := by
  intro ι _ _ K o d A hA f
  let B := A ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)
  have hB : B.PosDef := hA.kronecker PosDef.one
  have h := GaussianQuadraticIntegral.proof B 0 hB
  dsimp only at h
  simp only [zero_dotProduct, add_zero, zero_div, Real.exp_zero, mul_one] at h
  have hf : f = fun z => Real.exp (-(z ⬝ᵥ (B *ᵥ z)) / 2) := by
    funext z
    rw [show z ⬝ᵥ (B *ᵥ z) = _ from quadratic_kronecker_one A z]
  have hcard : Fintype.card {x : ι // x ≠ o} = Fintype.card ι - 1 := by
    rw [Fintype.card_subtype_compl (· = o), Fintype.card_subtype_eq]
  have hdet : B.det = A.det ^ d := by
    simp [B, det_kronecker]
  have hpow : (Real.sqrt B.det)⁻¹ = A.det ^ (-(d : ℝ) / 2) := by
    rw [hdet, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hA.det_pos.le]
    rw [show -(d : ℝ) / 2 = -((d : ℝ) * (1 / 2)) by ring, Real.rpow_neg hA.det_pos.le]
  rw [hf]
  refine ⟨h.1, ?_⟩
  rw [h.2, hpow, Fintype.card_prod, Fintype.card_fin, hcard, Nat.mul_comm, mul_comm]

end SigmaModel.Bg
