module

public import SigmaModel.Statements.Bg.Sphere.Calculus
public import Mathlib.Tactic.Module

/-!
# SphereCalculus

The normalized rotation generators reconstruct the tangent projection of L213–L215.
Their energy agrees with the projected coordinate directions of L5456–L5467.
-/

public section

namespace SigmaModel.Bg
namespace SphereCalculus

private noncomputable abbrev axis {n : ℕ} (i : Fin n) : Amb n :=
  EuclideanSpace.single i 1

private theorem sum_coordinates {n : ℕ} (v : Amb n) : (∑ i, v i • axis i) = v := by
  ext j
  simp [axis, Pi.single_apply]

private theorem sum_coordinates_sq {n : ℕ} (q : Sph n) : (∑ i, (q.val i) ^ 2) = 1 := by
  have hq := congrArg (· ^ 2) (norm_eq_of_mem_sphere q)
  rw [EuclideanSpace.norm_sq_eq] at hq
  simpa only [Real.norm_eq_abs, sq_abs, one_pow] using hq

private theorem planeGenerator_apply {n : ℕ} (a : RotPlane n) (q : Amb n) :
    planeGenerator a q = q a.val.1 • axis a.val.2 - q a.val.2 • axis a.val.1 := by
  simp [planeGenerator, spinGenerator, axis, EuclideanSpace.inner_single_left]

private theorem sum_ordered_pairs {n : ℕ} {M : Type*} [AddCommMonoid M]
    (f : Fin n × Fin n → M)
    (hswap : ∀ i j, f (j, i) = f (i, j)) (hdiag : ∀ i, f (i, i) = 0) :
    (∑ i, ∑ j, f (i, j)) = 2 • ∑ a : RotPlane n, f a := by
  classical
  let p : Fin n × Fin n → Prop := fun a => a.1 < a.2
  let r : Fin n × Fin n → Prop := fun a => a.2 < a.1
  have split := Fintype.sum_subtype_add_sum_subtype p f
  have rest := Fintype.sum_subtype_add_sum_subtype
    (fun a : {a // ¬p a} => r a.val) (fun a => f a.val)
  let lower : {a : {a // ¬p a} // r a.val} ≃ RotPlane n :=
    { toFun := fun a => ⟨a.val.val.swap, a.property⟩
      invFun := fun a => ⟨⟨a.val.swap, not_lt_of_ge a.property.le⟩, a.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hlower : (∑ a : {a : {a // ¬p a} // r a.val}, f a.val.val) =
      ∑ a : RotPlane n, f a.val :=
    Fintype.sum_equiv lower _ _ fun a => (hswap a.val.val.1 a.val.val.2).symm
  have hdiag' (a : {a : {a // ¬p a} // ¬ r a.val}) : f a.val.val = 0 := by
    have he : a.val.val.1 = a.val.val.2 :=
      le_antisymm (le_of_not_gt a.property) (le_of_not_gt a.val.property)
    change f (a.val.val.1, a.val.val.2) = 0
    rw [he]
    exact hdiag _
  rw [← Fintype.sum_prod_type, ← split, ← rest, hlower, Finset.sum_eq_zero (fun a _ => hdiag' a)]
  simp [p, two_smul]

variable {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℝ M]

private theorem bilinear_sub_smul (B : Amb n →ₗ[ℝ] Amb n →ₗ[ℝ] M)
    (a c : ℝ) (u v : Amb n) :
    B (a • u - c • v) (a • u - c • v) =
      a ^ 2 • B u u - a • (c • B u v) - a • (c • B v u) + c ^ 2 • B v v := by
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply]
  module

private theorem sum_bilinear_left (B : Amb n →ₗ[ℝ] Amb n →ₗ[ℝ] M)
    (v w : Amb n) : (∑ i, v i • B (axis i) w) = B v w := by
  calc
    _ = B (∑ i, v i • axis i) w := by
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
    _ = _ := by rw [sum_coordinates]

private theorem sum_bilinear_right (B : Amb n →ₗ[ℝ] Amb n →ₗ[ℝ] M)
    (v w : Amb n) : (∑ i, v i • B w (axis i)) = B w v :=
  sum_bilinear_left B.flip v w

private theorem sum_bilinear_plane_row (B : Amb n →ₗ[ℝ] Amb n →ₗ[ℝ] M)
    (q : Sph n) (i : Fin n) :
    (∑ j, B (q.val i • axis j - q.val j • axis i) (q.val i • axis j - q.val j • axis i)) =
      q.val i ^ 2 • (∑ j, B (axis j) (axis j)) - q.val i • B q (axis i) -
        q.val i • B (axis i) q + B (axis i) (axis i) := by
  simp_rw [bilinear_sub_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [← Finset.smul_sum, ← Finset.smul_sum, ← Finset.smul_sum, ← Finset.sum_smul,
    sum_bilinear_left, sum_bilinear_right, sum_coordinates_sq, one_smul]

private theorem sum_bilinear_planes (B : Amb n →ₗ[ℝ] Amb n →ₗ[ℝ] M) (q : Sph n) :
    (∑ a : RotPlane n, B (planeGenerator a q) (planeGenerator a q)) =
      (∑ i, B (axis i) (axis i)) - B q q := by
  let g (i j : Fin n) := q.val i • axis j - q.val j • axis i
  have hswap (i j : Fin n) : g j i = -g i j := by simp [g]
  have hdiag (i : Fin n) : g i i = 0 := sub_self _
  have hpairs := sum_ordered_pairs (fun p => B (g p.1 p.2) (g p.1 p.2))
    (fun i j => by simp [hswap i j]) (fun i => by simp [hdiag i])
  have hsum : (∑ i, ∑ j, B (g i j) (g i j)) =
      (2 : ℝ) • ((∑ i, B (axis i) (axis i)) - B q q) := by
    simp_rw [g, sum_bilinear_plane_row, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [← Finset.sum_smul, sum_coordinates_sq, one_smul,
      sum_bilinear_right, sum_bilinear_left]
    module
  rw [hpairs, ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat] at hsum
  have h := congrArg (fun m : M => (2 : ℝ)⁻¹ • m) hsum
  simpa only [smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul,
    g, ← planeGenerator_apply] using h

private theorem sum_bilinear_projected (B : Amb n →ₗ[ℝ] Amb n →ₗ[ℝ] M) (q : Sph n) :
    (∑ i, B (spinProj q (axis i)) (spinProj q (axis i))) =
      (∑ i, B (axis i) (axis i)) - B q q := by
  have hproj (i : Fin n) : spinProj q (axis i) = (1 : ℝ) • axis i - q.val i • (q : Amb n) := by
    simp [spinProj, axis, EuclideanSpace.inner_single_right]
  simp_rw [hproj, bilinear_sub_smul, one_pow, one_smul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [sum_bilinear_left, sum_bilinear_right, ← Finset.sum_smul, sum_coordinates_sq, one_smul]
  abel

private theorem reconstruct (n : ℕ) (q : Sph n) (v : Amb n) :
    (∑ a : RotPlane n, inner ℝ (planeGenerator a q) v • planeGenerator a q) = spinProj q v := by
  let B : Amb n →ₗ[ℝ] Amb n →ₗ[ℝ] Amb n :=
    LinearMap.mk₂ ℝ (fun u w => inner ℝ u v • w)
      (by intros; simp [inner_add_left, add_smul])
      (by intros; simp [real_inner_smul_left, mul_smul])
      (by intros; simp [smul_add])
      (by intro c u w; exact smul_comm (inner ℝ u v) c w)
  have h := sum_bilinear_planes B q
  change (∑ a : RotPlane n, inner ℝ (planeGenerator a q) v • planeGenerator a q) =
    (∑ i, inner ℝ (axis i) v • axis i) - inner ℝ (q : Amb n) v • (q : Amb n) at h
  have haxis (i : Fin n) : inner ℝ (axis i) v = v i := by
    simp [axis, EuclideanSpace.inner_single_left]
  simpa only [haxis, sum_coordinates, spinProj] using h

private theorem energy {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (n : ℕ) (q : Sph n) (D : Amb n →L[ℝ] E) :
    (∑ a : RotPlane n, ‖D (planeGenerator a q)‖ ^ 2) =
      ∑ i, ‖D (spinProj q (axis i))‖ ^ 2 := by
  let B : Amb n →ₗ[ℝ] Amb n →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun u v => inner ℝ (D u) (D v))
      (by intros; simp [inner_add_left])
      (by intros; simp [real_inner_smul_left])
      (by intros; simp [inner_add_right])
      (by intros; simp [real_inner_smul_right])
  have h := (sum_bilinear_planes B q).trans (sum_bilinear_projected B q).symm
  change (∑ a : RotPlane n, inner ℝ (D (planeGenerator a q)) (D (planeGenerator a q))) =
    ∑ i, inner ℝ (D (spinProj q (axis i))) (D (spinProj q (axis i))) at h
  simpa only [real_inner_self_eq_norm_sq] using h

end SphereCalculus

theorem SphereCalculus.proof : SphereCalculus.Stmt := by
  intro n q
  exact ⟨reconstruct n q, fun D => energy n q D⟩

end SigmaModel.Bg
