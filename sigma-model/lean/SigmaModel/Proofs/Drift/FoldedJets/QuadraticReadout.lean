module

public import SigmaModel.Proofs.Drift.FoldedJets.EnergySplit
public import SigmaModel.Proofs.Drift.FoldedJets.ExactInput
public import SigmaModel.Proofs.Drift.FiniteJoint.Phase

/-!
# Matrix Gram energies on finite ambient fields, L2219–2224.
-/

public section

namespace SigmaModel.DriftFoldedJets

open scoped Matrix

variable {X R : Type} [Fintype X] [Fintype R] {n : ℕ}

theorem row_norm_quad (D : Matrix R X ℝ) (q : X → Amb n) :
    (∑ r, ‖fieldApply D q r‖^2)/2 =
      DriftTorus.kineticGram (Dᵀ * D) (fun x y => inner ℝ (q x) (q y)) := by
  have h := field_adjoint D (fieldApply D q) q
  unfold DriftTorus.kineticGram fieldInner at *
  simp only [real_inner_self_eq_norm_sq] at h
  rw [h]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  unfold fieldApply kerT
  simp only [sum_inner, real_inner_smul_left, Matrix.mul_apply, Matrix.transpose_apply]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro r _
  ring

end SigmaModel.DriftFoldedJets
