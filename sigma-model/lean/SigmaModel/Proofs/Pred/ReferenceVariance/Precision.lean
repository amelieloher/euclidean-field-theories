module

public import SigmaModel.Defs.Pred.Matrix
public import Mathlib.Analysis.Matrix.Order

/-!
# Positive block precision from a constant nullspace
P2:L5455. Adapted from `SigmaModel/Proofs/Model/Free/FreeInverse.lean`
in the sigma-model repository.
-/

public section

namespace SigmaModel.Pred

open Compact Finset Matrix
open scoped Matrix

theorem quadratic_dot {X : Type} [Fintype X]
    (K : Matrix X X ℝ) (f : X → ℝ) :
    quadratic K f = f ⬝ᵥ K *ᵥ f := by
  simp [quadratic, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]

/-- A symmetric matrix with nonnegative quadratic form is positive semidefinite. -/
theorem posSemidef_of_quadratic {X : Type} [Fintype X]
    (K : Matrix X X ℝ) (hs : K.transpose = K) (h : ∀ f, 0 ≤ quadratic K f) :
    K.PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, ?_⟩
  · simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hs
  · intro f
    rw [star_trivial, ← quadratic_dot]
    exact h f

/-- A block average preserving constants makes a semidefinite precision positive
definite when its nullspace consists of constant vectors. -/
theorem add_gram_posDef_of_constant_kernel {X Y : Type} [Fintype X] [Fintype Y] [Nonempty Y]
    (K : Matrix X X ℝ) (Q : Matrix Y X ℝ) (hK : K.PosSemidef)
    (hker : ∀ f, K *ᵥ f = 0 → ∃ c : ℝ, ∀ x, f x = c)
    (hQ : ∀ y, ∑ x, Q y x = 1) : (K + Q.transpose * Q).PosDef := by
  have hgram : (Q.transpose * Q).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self Q
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨(hK.add hgram).isHermitian, ?_⟩
  intro f hf
  have hform : f ⬝ᵥ ((Q.transpose * Q) *ᵥ f) = (Q *ᵥ f) ⬝ᵥ (Q *ᵥ f) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [star_trivial, Matrix.add_mulVec, dotProduct_add, hform]
  have hk : 0 ≤ f ⬝ᵥ K *ᵥ f := by
    simpa only [star_trivial] using hK.dotProduct_mulVec_nonneg f
  have hq : 0 ≤ (Q *ᵥ f) ⬝ᵥ (Q *ᵥ f) := by
    simpa only [star_trivial] using dotProduct_star_self_nonneg (Q *ᵥ f)
  refine lt_of_le_of_ne (add_nonneg hk hq) fun hz => ?_
  have hkf : K *ᵥ f = 0 := hK.dotProduct_mulVec_zero_iff.mp (by
    rw [star_trivial]
    linarith)
  have hqf : Q *ᵥ f = 0 := dotProduct_self_eq_zero.mp (by linarith)
  obtain ⟨c, hc⟩ := hker f hkf
  obtain ⟨y⟩ := ‹Nonempty Y›
  have h := congrFun hqf y
  simp only [Matrix.mulVec, dotProduct, hc, ← sum_mul, hQ, one_mul, Pi.zero_apply] at h
  exact hf (funext fun x => (hc x).trans h)

end SigmaModel.Pred
