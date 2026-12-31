module

public import Phi44.Proofs.S1314.Cubic.WickTensor
public import Phi44.Proofs.S1314.Cubic.WickSource
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Symmetries of the cubic kernel equation

The diagonal translations and the permutations of the three legs
preserve the cubic equation. Uniqueness of the finite matrix solution
therefore gives both symmetries of the resolvent kernel.
-/

open Matrix Finset
open scoped Matrix Kronecker

namespace Phi44.Proofs

private theorem cubic_matrix_solve_equivariant {X : Type} [Fintype X] [DecidableEq X]
    (M : Matrix X X ℝ) (hM : IsUnit M.det) (e : Equiv.Perm X)
    (hME : ∀ i j, M (e i) (e j) = M i j) (Z : X → ℝ) (hZ : ∀ i, Z (e i) = Z i) :
    ∀ i, (M⁻¹ *ᵥ Z) (e i) = (M⁻¹ *ᵥ Z) i := by
  let F := M⁻¹ *ᵥ Z
  have hF : M *ᵥ F = Z := by rw [mulVec_mulVec, mul_nonsing_inv _ hM, one_mulVec]
  have hFE : M *ᵥ (fun i => F (e i)) = Z := by
    funext i
    change (∑ j, M i j * F (e j)) = _
    calc
      _ = ∑ j, M (e i) (e j) * F (e j) := by simp only [hME]
      _ = ∑ j, M (e i) j * F j := Equiv.sum_comp e (fun j => M (e i) j * F j)
      _ = Z (e i) := congrFun hF (e i)
      _ = _ := hZ i
  have he := congrArg (fun v => M⁻¹ *ᵥ v) hFE
  rw [mulVec_mulVec, nonsing_inv_mul _ hM, one_mulVec] at he
  exact congrFun he

private theorem cubic_tensorMatrix_shift_entry {X : Type} [DecidableEq X]
    (A : Matrix X X ℝ) (u : ℝ) (e : Equiv.Perm X) (hA : ∀ x y, A (e x) (e y) = A x y)
    (i j : X × X × X) :
    cubicTensorMatrix A u ((e.prodCongr (e.prodCongr e)) i) ((e.prodCongr (e.prodCongr e)) j) =
      cubicTensorMatrix A u i j := by
  rcases j with ⟨x, y, z⟩
  rcases i with ⟨i, j, k⟩
  change cubicTensorMatrix A u (e i, e j, e k) (e x, e y, e z) = _
  simp only [cubicTensorMatrix, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    kronecker_apply, Prod.mk.injEq, Equiv.apply_eq_iff_eq, hA]

/-- Every permutation acting on all three legs which leaves the
precision and the source kernel invariant also leaves the resolvent
kernel invariant. -/
public theorem cubic_tensor_resolvent_invariant {X : Type} [Fintype X] [DecidableEq X]
    (A : Matrix X X ℝ) (hA : A.PosSemidef) {u : ℝ} (hu : 0 < u)
    (e : Equiv.Perm X) (hAe : ∀ x y, A (e x) (e y) = A x y)
    (Z : X × X × X → ℝ) (hZ : ∀ x y z, Z (e x, e y, e z) = Z (x, y, z))
    (x y z : X) :
    ((cubicTensorMatrix A u)⁻¹ *ᵥ Z) (e x, e y, e z) = ((cubicTensorMatrix A u)⁻¹ *ᵥ Z) (x, y, z) := by
  have hU : IsUnit (cubicTensorMatrix A u).det :=
    (isUnit_iff_isUnit_det _).mp (cubic_tensorMatrix_posDef hA hu).isUnit
  exact cubic_matrix_solve_equivariant (cubicTensorMatrix A u) hU (e.prodCongr (e.prodCongr e))
    (cubic_tensorMatrix_shift_entry A u e hAe) Z (fun p => hZ p.1 p.2.1 p.2.2) (x, y, z)

private def swapFirst {X : Type} : Equiv.Perm (X × X × X) :=
  ⟨fun p => (p.2.1, p.1, p.2.2), fun p => (p.2.1, p.1, p.2.2),
    fun _ => rfl, fun _ => rfl⟩

private def swapLast {X : Type} : Equiv.Perm (X × X × X) :=
  Equiv.refl X |>.prodCongr (Equiv.prodComm X X)

private theorem cubic_tensorMatrix_swapFirst {X : Type} [DecidableEq X]
    (A : Matrix X X ℝ) (u : ℝ) (p q : X × X × X) :
    cubicTensorMatrix A u (swapFirst p) (swapFirst q) = cubicTensorMatrix A u p q := by
  rcases p with ⟨i, j, k⟩
  rcases q with ⟨x, y, z⟩
  simp only [cubicTensorMatrix, Matrix.add_apply, Matrix.smul_apply, kronecker_apply,
    swapFirst, Equiv.coe_fn_mk, Matrix.one_apply, Prod.mk.injEq, smul_eq_mul]
  by_cases h₁ : i = x <;> by_cases h₂ : j = y <;> by_cases h₃ : k = z <;> simp [h₁, h₂, h₃, add_comm, add_left_comm]

private theorem cubic_tensorMatrix_swapLast {X : Type} [DecidableEq X]
    (A : Matrix X X ℝ) (u : ℝ) (p q : X × X × X) :
    cubicTensorMatrix A u (swapLast p) (swapLast q) = cubicTensorMatrix A u p q := by
  rcases p with ⟨i, j, k⟩
  rcases q with ⟨x, y, z⟩
  simp only [cubicTensorMatrix, Matrix.add_apply, Matrix.smul_apply, kronecker_apply,
    swapLast, Equiv.prodCongr_apply, Matrix.one_apply,
    Prod.mk.injEq, smul_eq_mul]
  by_cases h₁ : i = x <;> by_cases h₂ : j = y <;> by_cases h₃ : k = z <;> simp [h₁, h₂, h₃, add_comm, add_left_comm]

/-- The three-index Gaussian resolvent preserves the two adjacent
exchange symmetries of the source kernel. -/
public theorem cubic_tensor_resolvent_symmetric {X : Type} [Fintype X] [DecidableEq X]
    (A : Matrix X X ℝ) (hA : A.PosSemidef) {u : ℝ} (hu : 0 < u) (Z : X × X × X → ℝ)
    (hZ₁ : ∀ i j k, Z (j, i, k) = Z (i, j, k))
    (hZ₂ : ∀ i j k, Z (i, k, j) = Z (i, j, k)) :
    let F := (cubicTensorMatrix A u)⁻¹ *ᵥ Z
    (∀ i j k, F (j, i, k) = F (i, j, k)) ∧ (∀ i j k, F (i, k, j) = F (i, j, k)) := by
  intro F
  have hU : IsUnit (cubicTensorMatrix A u).det :=
    (isUnit_iff_isUnit_det _).mp (cubic_tensorMatrix_posDef hA hu).isUnit
  exact ⟨fun i j k => cubic_matrix_solve_equivariant _ hU swapFirst (cubic_tensorMatrix_swapFirst A u)
      Z (fun p => hZ₁ p.1 p.2.1 p.2.2) (i, j, k),
    fun i j k => cubic_matrix_solve_equivariant _ hU swapLast (cubic_tensorMatrix_swapLast A u)
      Z (fun p => hZ₂ p.1 p.2.1 p.2.2) (i, j, k)⟩

public theorem cubic_sourceKernel_symmetric {X Y : Type} [Fintype Y]
    (J : Matrix Y X ℝ) (v : Y → ℝ) :
    (∀ i j k, cubicSourceKernel J v (j, i, k) = cubicSourceKernel J v (i, j, k)) ∧
      (∀ i j k, cubicSourceKernel J v (i, k, j) = cubicSourceKernel J v (i, j, k)) := by
  constructor <;> (intro i j k; exact sum_congr rfl fun x _ => by unfold cubicRankOne; ring)

public theorem cubic_sourceKernel_invariant {X Y : Type} [Fintype Y]
    (J : Matrix Y X ℝ) (v : Y → ℝ) (e : Equiv.Perm X) (d : Equiv.Perm Y)
    (hJ : ∀ x y, J (d x) (e y) = J x y) (hv : ∀ x, v (d x) = v x) (i j k : X) :
    cubicSourceKernel J v (e i, e j, e k) = cubicSourceKernel J v (i, j, k) := by
  unfold cubicSourceKernel cubicRankOne
  calc
    _ = ∑ x, v (d x) * (J (d x) (e i) * J (d x) (e j) * J (d x) (e k)) :=
      (Equiv.sum_comp d _).symm
    _ = _ := by simp only [hJ, hv]

end Phi44.Proofs
