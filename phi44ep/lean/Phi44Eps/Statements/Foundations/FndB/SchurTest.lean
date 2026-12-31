module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# Schur's test for a symmetric matrix with nonnegative entries

Background with a proof (paper `paper/phi44eps.tex`, lines 5650, 5785, 6653, 9389; survey row B19): `⟨v, Γ v⟩ ≤ ∑ₓ (∑_y Γ(x,y)) v(x)²`. For a translation invariant matrix all rows have the same sum.
-/

public section

open scoped Matrix

namespace Phi44Eps

/-- **Schur's test**: `⟨v, Γ v⟩ ≤ ∑ₓ (∑_y Γ(x,y)) v(x)²` for a symmetric matrix with nonnegative entries. -/
theorem dotProduct_mulVec_le_rowSum {X : Type*} [Fintype X] {Γ : Matrix X X ℝ} (hs : Γ.IsSymm) (h0 : ∀ x y, 0 ≤ Γ x y) (v : X → ℝ) :
    v ⬝ᵥ (Γ *ᵥ v) ≤ ∑ x, (∑ y, Γ x y) * v x ^ 2 := by
  have h1 : v ⬝ᵥ (Γ *ᵥ v) = ∑ x, ∑ y, Γ x y * (v x * v y) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  have h2 : ∑ x, ∑ y, Γ x y * v y ^ 2 = ∑ x, ∑ y, Γ x y * v x ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [hs.apply x y]
  have h3 : ∑ x, ∑ y, Γ x y * (v x * v y) ≤ ∑ x, ∑ y, (Γ x y * v x ^ 2 + Γ x y * v y ^ 2) / 2 := by
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    nlinarith [mul_nonneg (h0 x y) (sq_nonneg (v x - v y))]
  have h4 : ∑ x, ∑ y, (Γ x y * v x ^ 2 + Γ x y * v y ^ 2) / 2 = (∑ x, ∑ y, Γ x y * v x ^ 2 + ∑ x, ∑ y, Γ x y * v y ^ 2) * 2⁻¹ := by
    simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib]
  have h5 : ∑ x, (∑ y, Γ x y) * v x ^ 2 = ∑ x, ∑ y, Γ x y * v x ^ 2 := by simp only [Finset.sum_mul]
  rw [h2] at h4
  rw [h1, h5]
  linarith

end Phi44Eps
