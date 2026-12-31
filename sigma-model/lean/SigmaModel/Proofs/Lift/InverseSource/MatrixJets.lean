module

public import SigmaModel.Proofs.Lift.FlatScore.JetBounds
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Matrix-vector jets in the coordinate sup norm

L3958–L3967 and L4036–L4039. The coordinate count controls the bilinear
matrix action, and one small factor is retained in its difference.
-/

public section

open scoped Matrix Matrix.Norms.Elementwise

namespace SigmaModel.LiftInverseSource

open LiftFlatScore

noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]

private def vectorAction (A : I → J → ℝ) : (J → ℝ) →L[ℝ] I → ℝ :=
  ({
    toFun := fun v => A *ᵥ v
    map_add' := fun u v => Matrix.mulVec_add A u v
    map_smul' := fun a v => Matrix.mulVec_smul A a v
  } : (J → ℝ) →ₗ[ℝ] I → ℝ).toContinuousLinearMap

/-- The multiplication of an entrywise matrix by a coordinate vector. -/
def matrixVector : (I → J → ℝ) →L[ℝ] (J → ℝ) →L[ℝ] I → ℝ :=
  ({
    toFun := vectorAction
    map_add' := by
      intro A B
      ext v i
      change ((A + B) *ᵥ v) i = (A *ᵥ v + B *ᵥ v) i
      exact congrFun (Matrix.add_mulVec A B v) i
    map_smul' := by
      intro a A
      ext v i
      change ((a • A) *ᵥ v) i = (a • (A *ᵥ v)) i
      exact congrFun (Matrix.smul_mulVec a A v) i
  } : (I → J → ℝ) →ₗ[ℝ] (J → ℝ) →L[ℝ] I → ℝ).toContinuousLinearMap

theorem matrixVector_apply (A : I → J → ℝ) (v : J → ℝ) :
    matrixVector A v = A *ᵥ v := by rfl

theorem matrixVector_norm_le : ‖(matrixVector : (I → J → ℝ) →L[ℝ] _)‖ ≤
    (Fintype.card J : ℝ) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Nat.cast_nonneg _)
  intro A
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [matrixVector_apply]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  change ‖∑ j, A i j * v j‖ ≤ _
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _j : J, ‖A‖ * ‖v‖ := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [norm_mul]
      exact mul_le_mul ((norm_le_pi_norm (A i) j).trans (norm_le_pi_norm A i))
        (norm_le_pi_norm v j) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp [nsmul_eq_mul, mul_assoc]

/-- The sup-coordinate operator norm is bounded by the largest absolute row sum. -/
theorem matrixVector_row_norm (A : I → J → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hrow : ∀ i, ∑ j, |A i j| ≤ B) : ‖matrixVector A‖ ≤ B := by
  apply ContinuousLinearMap.opNorm_le_bound _ hB
  intro v
  rw [matrixVector_apply]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  change ‖∑ j, A i j * v j‖ ≤ _
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ j, |A i j| * ‖v‖ := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v j) (abs_nonneg _)
    _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (hrow i) (norm_nonneg _)

theorem mulVec_jet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℕ} {x : E} {A B : ℝ} {f : E → I → J → ℝ} {g : E → J → ℝ}
    (hf : JetAt r f x A) (hg : JetAt r g x B) :
    JetAt r (fun y => f y *ᵥ g y) x (2 ^ r * (Fintype.card J : ℝ) * A * B) := by
  have h := hf.bilinear hg matrixVector
  refine (h.mono ?_).congr (Filter.Eventually.of_forall fun y => (matrixVector_apply _ _).symm)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left matrixVector_norm_le (by positivity)) hf.nonneg) hg.nonneg

end

end SigmaModel.LiftInverseSource
