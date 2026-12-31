module

public import SigmaModel.Statements.Bg.Sphere.RotationGroup
public import Mathlib.Topology.Instances.Matrix

/-! # RotationGroupCompact (L224–238, L3280, L4710, L4753). -/

public section

open scoped Matrix

namespace SigmaModel.Bg

theorem RotationGroupCompact.proof : RotationGroupCompact.Stmt := by
  intro n
  let M := Matrix (Fin n) (Fin n) ℝ
  let G := Matrix.specialOrthogonalGroup (Fin n) ℝ
  have h1 : IsClosed {A : M | A * Aᵀ = 1} :=
    isClosed_eq (continuous_id.mul continuous_id.matrix_transpose) continuous_const
  have h2 : IsClosed {A : M | A.det = 1} := isClosed_eq continuous_id.matrix_det continuous_const
  have hc : IsClosed (G : Set M) := by
    convert h1.inter h2 using 1
    ext A
    change A ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ ↔ A * Aᵀ = 1 ∧ A.det = 1
    rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  let cube : Set M := Set.univ.pi (fun _ => Set.univ.pi fun _ => Set.Icc (-1) 1)
  have hcube : IsCompact cube :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  refine isCompact_iff_compactSpace.mp (hcube.of_isClosed_subset hc ?_)
  intro A hA
  change A ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ at hA
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff] at hA
  intro i _ j _
  have hii := congrArg (fun B : M => B i i) hA.1
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at hii
  have hs : (A i j) ^ 2 ≤ (1 : ℝ) ^ 2 := by
    rw [pow_two, one_pow, ← hii]
    exact Finset.single_le_sum (fun k _ => mul_self_nonneg (A i k)) (Finset.mem_univ j)
  exact abs_le_of_sq_le_sq' hs zero_le_one

end SigmaModel.Bg
