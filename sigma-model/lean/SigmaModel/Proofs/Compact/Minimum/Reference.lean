module

public import SigmaModel.Proofs.Compact.Minimum.Array
public import SigmaModel.Proofs.Compact.Minimum.Quadratic

/-!
# Reference Hessian in ambient scalar coordinates (P2:L1046–1049).

It is the projected scalar precision plus the normal quadratic penalty.
-/

public section

namespace SigmaModel.CompactMinimumTools

open Compact
open scoped Matrix

noncomputable section

variable {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ}

@[expose] def projectedBasis (T : Config X n) (x : X) (i : Fin n) : Amb n :=
  SpinOutput.project (T x) (EuclideanSpace.basisFun (Fin n) ℝ i)

@[expose] def normalBasis (T : Config X n) (x : X) (i : Fin n) : ℝ :=
  inner ℝ (T x : Amb n) (EuclideanSpace.basisFun (Fin n) ℝ i)

@[expose] def referenceHessian (T : Config X n) (A : Matrix X X ℝ) :
    Matrix (X × Fin n) (X × Fin n) ℝ :=
  fun xi yj => A xi.1 yj.1 * inner ℝ (projectedBasis T xi.1 xi.2)
    (projectedBasis T yj.1 yj.2) +
    if xi.1 = yj.1 then normalBasis T xi.1 xi.2 * normalBasis T yj.1 yj.2 else 0

omit [Fintype X] [DecidableEq X] in
theorem projectedBasis_norm (T : Config X n) (x : X) (i : Fin n) :
    ‖projectedBasis T x i‖ ≤ 1 := by
  exact (SpinOutput.project_norm_le _ _).trans (by simp)

omit [Fintype X] [DecidableEq X] in
theorem normalBasis_abs (T : Config X n) (x : X) (i : Fin n) :
    |normalBasis T x i| ≤ 1 := by
  unfold normalBasis
  exact (abs_real_inner_le_norm _ _).trans (by simp)

omit [Fintype X] in
theorem referenceHessian_symm (T : Config X n) (A : Matrix X X ℝ)
    (hA : A.IsSymm) : (referenceHessian T A).IsSymm := by
  ext xi yj
  have he : A yj.1 xi.1 = A xi.1 yj.1 := congrFun (congrFun hA xi.1) yj.1
  simp only [Matrix.transpose_apply, referenceHessian, he,
    real_inner_comm (projectedBasis T yj.1 yj.2) (projectedBasis T xi.1 xi.2)]
  by_cases h : xi.1 = yj.1
  · simp [h, mul_comm (normalBasis T yj.1 yj.2)]
  · simp [h, Ne.symm h]

omit [Fintype X] in
theorem referenceHessian_abs (T : Config X n) (A : Matrix X X ℝ)
    (xi yj : X × Fin n) :
    |referenceHessian T A xi yj| ≤ |A xi.1 yj.1| + if xi.1 = yj.1 then 1 else 0 := by
  unfold referenceHessian
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  apply add_le_add
  · apply mul_le_of_le_one_right (abs_nonneg _)
    exact (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_right (projectedBasis_norm T xi.1 xi.2)
        (norm_nonneg (projectedBasis T yj.1 yj.2))).trans
        (by simpa using projectedBasis_norm T yj.1 yj.2))
  · split
    · rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right (normalBasis_abs T xi.1 xi.2)
        (abs_nonneg _)).trans (by simpa using normalBasis_abs T yj.1 yj.2)
    · simp

omit [DecidableEq X] in
theorem ambientArray_sum_basis (z : X × Fin n → ℝ) (x : X) :
    ambientArray z x = ∑ i, z (x, i) • EuclideanSpace.basisFun (Fin n) ℝ i := by
  simpa only [EuclideanSpace.basisFun_repr, ambientArray_apply] using
    ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr (ambientArray z x)).symm

omit [DecidableEq X] in
theorem tangent_sum_basis (T : Config X n) (z : X × Fin n → ℝ) (x : X) :
    (tangentArray T z x : Amb n) = ∑ i, z (x, i) • projectedBasis T x i := by
  rw [tangentArray_apply, ambientArray_sum_basis, map_sum]
  simp only [map_smul, Submodule.coe_sum, Submodule.coe_smul, projectedBasis]

omit [DecidableEq X] in
theorem normal_sum_basis (T : Config X n) (z : X × Fin n → ℝ) (x : X) :
    inner ℝ (T x : Amb n) (ambientArray z x) =
      ∑ i, z (x, i) * normalBasis T x i := by
  rw [ambientArray_sum_basis, inner_sum]
  simp only [real_inner_smul_right, normalBasis]

private theorem split_squared (T : Sph n) (v : Amb n) :
    ‖(SpinOutput.project T v : Amb n)‖ ^ 2 + inner ℝ (T : Amb n) v ^ 2 = ‖v‖ ^ 2 := by
  have h : v = (SpinOutput.project T v : Amb n) + inner ℝ (T : Amb n) v • (T : Amb n) := by
    rw [SpinOutput.project_coe, Bg.spinProj]; abel
  conv_rhs => rw [h]
  have hz : inner ℝ (SpinOutput.project T v : Amb n) (T : Amb n) = 0 := by
    rw [real_inner_comm]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (SpinOutput.project T v).property
  simp [norm_add_sq_real, real_inner_smul_right, hz, norm_smul, Real.norm_eq_abs]

theorem referenceHessian_quadratic (T : Config X n) (A : Matrix X X ℝ)
    (z : X × Fin n → ℝ) :
    quadratic (referenceHessian T A) z =
      (∑ x, ∑ y, A x y * inner ℝ (tangentArray T z x : Amb n) (tangentArray T z y : Amb n)) +
      ∑ x, inner ℝ (T x : Amb n) (ambientArray z x) ^ 2 := by
  classical
  unfold quadratic
  simp only [referenceHessian, mul_add, add_mul, Finset.sum_add_distrib]
  congr 1
  · simp only [Fintype.sum_prod_type, tangent_sum_basis, inner_sum, sum_inner,
      real_inner_smul_left, real_inner_smul_right, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  · simp only [Fintype.sum_prod_type, normal_sum_basis, pow_two, Finset.sum_mul,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single x]
    · simp only [ite_true]
      exact Finset.sum_congr rfl fun j _ => by ring
    · intro y _ hy
      simp [Ne.symm hy]
    · simp

theorem referenceHessian_lower (T : Config X n) (A : Matrix X X ℝ) {γ : ℝ}
    (hA : ∀ v : X → ℝ, γ * ∑ x, v x ^ 2 ≤ quadratic A v)
    (z : X × Fin n → ℝ) :
    min γ 1 * ∑ i, z i ^ 2 ≤ quadratic (referenceHessian T A) z := by
  rw [referenceHessian_quadratic]
  have h := spin_quadratic_lower A hA (fun x => (tangentArray T z x : Amb n))
  have he : ∑ x : X, ‖ambientArray z x‖ ^ 2 = ∑ i, z i ^ 2 := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro x _
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    simp [ambientArray_apply, Real.norm_eq_abs]
  rw [← he]
  calc
    _ = min γ 1 * (∑ x : X, ‖(tangentArray T z x : Amb n)‖ ^ 2 +
        ∑ x : X, inner ℝ (T x : Amb n) (ambientArray z x) ^ 2) := by
      rw [← Finset.sum_add_distrib]
      simp only [tangentArray_apply, split_squared]
    _ ≤ γ * ∑ x : X, ‖(tangentArray T z x : Amb n)‖ ^ 2 +
        ∑ x : X, inner ℝ (T x : Amb n) (ambientArray z x) ^ 2 := by
      rw [mul_add]
      apply add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
      simpa using mul_le_mul_of_nonneg_right (min_le_right γ 1)
        (Finset.sum_nonneg fun x _ => sq_nonneg (inner ℝ (T x : Amb n) (ambientArray z x)))
    _ ≤ _ := add_le_add_left h _

end

end SigmaModel.CompactMinimumTools
