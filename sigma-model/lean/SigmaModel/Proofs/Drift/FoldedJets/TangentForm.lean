module

public import SigmaModel.Proofs.Obs.Gaussian.TangentGaussian

/-!
# Exact tangent precision correction, L1123, L1135 and L1920.
The mixed Schur correction becomes a scalar quadratic form on the normals.
-/

public section

namespace SigmaModel.DriftFoldedJets

open scoped Matrix

noncomputable section

variable {X R : Type} [Fintype X] [Fintype R] [DecidableEq X] {n : ℕ}

theorem mixed_error_inner (C : Matrix X X ℝ) (T : X → Sph n)
    (w : X → Amb n) (hw : ∀ x, inner ℝ (T x : Amb n) (w x) = 0) (x y : X) :
    inner ℝ (mixedError C T x y) (w x) =
      C⁻¹ x y * inner ℝ (T y : Amb n) (w x) := by
  unfold mixedError tang
  simp [real_inner_smul_left, inner_sub_left, hw]

/-- At exact precision the error of the projected Gaussian precision is
minus the mixed normal Schur form. -/
theorem exact_tangent_form (D : Matrix R X ℝ) (C : Matrix X X ℝ) (T : X → Sph n)
    (h : Dᵀ * D = C⁻¹) (w : X → Amb n)
    (hw : ∀ x, inner ℝ (T x : Amb n) (w x) = 0) :
    let m (y : X) := ∑ x, C⁻¹ x y * inner ℝ (T y : Amb n) (w x)
    fieldForm (tangentError D C T) w =
      -(∑ i, ∑ j, (C⁻¹ + radialError C T)⁻¹ i j * m i * m j) := by
  intro m
  unfold fieldForm tangentError
  simp only [h, sub_self, Matrix.zero_apply]
  simp
  let N : Matrix X X ℝ := (C⁻¹ + radialError C T)⁻¹
  change (∑ x, ∑ y, inner ℝ (w x) (∑ i, ∑ j,
      N i j • inner ℝ (mixedError C T y j) (w y) • mixedError C T x i)) =
    ∑ i, ∑ j, N i j * m i * m j
  simp only [inner_sum, real_inner_smul_right]
  have hr (x i : X) : inner ℝ (w x) (mixedError C T x i) =
      C⁻¹ x i * inner ℝ (T i : Amb n) (w x) :=
    (real_inner_comm _ _).trans (mixed_error_inner C T w hw x i)
  simp_rw [hr, mixed_error_inner C T w hw]
  unfold m
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  -- Reorder the two site sums and the two normal sums.
  conv_lhs =>
    enter [2, y]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  conv_lhs =>
    enter [2, y]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring

end

end SigmaModel.DriftFoldedJets
