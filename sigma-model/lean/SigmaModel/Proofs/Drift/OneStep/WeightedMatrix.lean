module

public import SigmaModel.Proofs.Bg.Kernels.Algebra.KernelAlgebra
public import SigmaModel.Proofs.Drift.MapRegularity.KernelBounds
import Mathlib.Tactic.NoncommRing

/-!
# Products and differences of uniformly localized matrices

L2348 and L2418. The inverse insertions are estimated in a common
weighted row and column norm. Telescoping gives the change of
an insertion product in its differentiated inputs.
-/

public section

open Finset

namespace SigmaModel.DriftMapOneStepBounds

open Bg

section

variable {X : Type} [Fintype X]
variable {r : X → X → ℝ} {a : ℝ}

theorem matrix_bound_add {C D : Matrix X X ℝ} {A B : ℝ}
    (hC : KernelBound r a C A A) (hD : KernelBound r a D B B) :
    KernelBound r a (C + D) (A+B) (A+B) := by
  constructor
  · intro x
    refine ⟨hasSum_fintype _ |>.summable, ?_⟩
    rw [tsum_fintype]
    have h₁ := (hC.1 x).2
    have h₂ := (hD.1 x).2
    rw [tsum_fintype] at h₁ h₂
    exact (sum_le_sum fun y _ => (mul_le_mul_of_nonneg_left
      (norm_add_le (C x y) (D x y)) (Real.exp_nonneg _)).trans_eq (mul_add _ _ _)).trans
        (by rw [Finset.sum_add_distrib]; exact add_le_add h₁ h₂)
  · intro y
    refine ⟨hasSum_fintype _ |>.summable, ?_⟩
    rw [tsum_fintype]
    have h₁ := (hC.2 y).2
    have h₂ := (hD.2 y).2
    rw [tsum_fintype] at h₁ h₂
    exact (sum_le_sum fun x _ => (mul_le_mul_of_nonneg_left
      (norm_add_le (C x y) (D x y)) (Real.exp_nonneg _)).trans_eq (mul_add _ _ _)).trans
        (by rw [Finset.sum_add_distrib]; exact add_le_add h₁ h₂)

omit [Fintype X] in
theorem matrix_bound_neg {C : Matrix X X ℝ} {A : ℝ}
    (hC : KernelBound r a C A A) : KernelBound r a (-C) A A := by
  simpa only [KernelBound, Matrix.neg_apply, norm_neg] using hC

theorem matrix_bound_mul (ha : 0 ≤ a) (hr : ∀ x y, 0 ≤ r x y)
    (ht : ∀ x y z, r x z ≤ r x y + r y z)
    {C D : Matrix X X ℝ} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hC : KernelBound r a C A A) (hD : KernelBound r a D B B) :
    KernelBound r a (C*D) (A*B) (A*B) := by
  have h := (Bg.KernelProduct.proof X X X ℝ r r r a C D A A B B
    ha hA hA hB hB hr hr ht hC hD).2
  have hm : (fun x z => ∑' y, C x y * D y z) = (C * D : Matrix X X ℝ) := by
    funext x z
    exact tsum_fintype _
  rwa [hm] at h

omit [Fintype X] in
theorem matrix_bound_entry {C : Matrix X X ℝ} {B : ℝ}
    (hC : KernelBound r a C B B) (x y : X) :
    |C x y| ≤ B * Real.exp (-a * r x y) := by
  have h := ((hC.1 x).1.le_tsum y (fun z _ => by positivity)).trans (hC.1 x).2
  rw [Real.norm_eq_abs] at h
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv]
  exact (le_div_iff₀ (Real.exp_pos _)).mpr (by simpa only [mul_comm] using h)

/-- The matrix product difference costs one change of either factor. -/
theorem matrix_product_change (ha : 0 ≤ a) (hr : ∀ x y, 0 ≤ r x y)
    (ht : ∀ x y z, r x z ≤ r x y + r y z)
    {C C' D D' : Matrix X X ℝ} {A B E F : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hE : 0 ≤ E) (hF : 0 ≤ F)
    (hC' : KernelBound r a C' A A) (hD : KernelBound r a D B B)
    (hCδ : KernelBound r a (C'-C) E E) (hDδ : KernelBound r a (D'-D) F F) :
    KernelBound r a (C'*D' - C*D) (A*F+E*B) (A*F+E*B) := by
  rw [show C'*D' - C*D = C'*(D'-D)+(C'-C)*D by noncomm_ring]
  exact matrix_bound_add (matrix_bound_mul ha hr ht hA hF hC' hDδ)
    (matrix_bound_mul ha hr ht hE hB hCδ hD)

end

end SigmaModel.DriftMapOneStepBounds
