module

public import SigmaModel.Defs.Obs.Tangent

/-!
# Window cancellation for FarResidual (L1378–L1393)

A finite row field can be compared to an arbitrary predictor using the window defect.
This identity retains separately the errors of the affine field and the tangent projections.
-/

public section

namespace SigmaModel.FarResidual

open scoped Matrix

variable {I R : Type} [Fintype I] [Fintype R] [DecidableEq I] {n : ℕ}

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [DecidableEq I] in
private theorem gram_action (D : Matrix R I ℝ) (w : I → V) (y : I) :
    (∑ r, D r y • (∑ x, D r x • w x)) = ∑ x, (Dᵀ * D) y x • w x := by
  classical
  simp only [Finset.smul_sum, smul_smul, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.sum_smul]
  exact Finset.sum_comm

omit [DecidableEq I] in
private theorem window_action (D : Matrix R I ℝ) (C : Matrix I I ℝ)
    (w : I → V) (x : I) :
    (∑ y, C x y • (∑ r, D r y • (∑ z, D r z • w z))) =
      ∑ z, (C * (Dᵀ * D)) x z • w z := by
  calc
    _ = ∑ y, C x y • (∑ z, (Dᵀ * D) y z • w z) := by
      exact Finset.sum_congr rfl fun y _ => congrArg (C x y • ·) (gram_action D w y)
    _ = _ := by
      let Q := Dᵀ * D
      change (∑ y, C x y • (∑ z, Q y z • w z)) = ∑ z, (C * Q) x z • w z
      simp only [Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
      exact Finset.sum_comm

/-- Remove the constant part of the covariance times the Gram matrix. -/
theorem window_defect_action (D : Matrix R I ℝ) (C : Matrix I I ℝ)
    (w : I → V) (x : I) :
    (∑ y, C x y • (∑ r, D r y • (∑ z, D r z • w z))) - w x =
      ∑ z, (C * (Dᵀ * D) - (1 : Matrix I I ℝ)) x z • w z := by
  classical
  rw [window_action]
  simp only [Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib]
  have hone : ∑ z, (1 : Matrix I I ℝ) x z • w z = w x := by
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hy
      simp [Ne.symm hy]
    · simp
  rw [hone]

end SigmaModel.FarResidual

