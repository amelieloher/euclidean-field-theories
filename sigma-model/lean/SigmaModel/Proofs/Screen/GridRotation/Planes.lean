module

public import SigmaModel.Defs.Screen.Profiles
public import SigmaModel.Proofs.Tools.SphereBasics.PairPotential
public import SigmaModel.Proofs.Bg.Sphere.Shortest.Reflection
public import SigmaModel.Proofs.FormCalc.Labels.LabelBasis
import Mathlib.Tactic.Ring

/-! Coordinate-plane decomposition of the extended velocity of L6087 and L6114. -/

public section

open scoped InnerProductSpace Matrix
open Finset

namespace SigmaModel.ScreenGridRotation

open Bg FormCalc

theorem spinMatrix_skew {n : ℕ} {A : Amb n →L[ℝ] Amb n} (hA : SpinSkew A) :
    (spinMatrix A).transpose = -spinMatrix A := by
  ext i j
  have h := hA (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  simpa [spinMatrix, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right] using h

/-- Each coordinate of a linear map is bounded by its operator norm. -/
theorem spinMatrix_entry_le {n : ℕ} (A : Amb n →L[ℝ] Amb n) (i j : Fin n) :
    |spinMatrix A i j| ≤ ‖A‖ := by
  change ‖(A (EuclideanSpace.single j 1) : Amb n).ofLp i‖ ≤ _
  calc
    _ ≤ ‖A (EuclideanSpace.single j 1)‖ := PiLp.norm_apply_le _ _
    _ ≤ ‖A‖ * ‖EuclideanSpace.single j (1 : ℝ)‖ := A.le_opNorm _
    _ = ‖A‖ := by simp

theorem spinMatrix_sub {n : ℕ} (A B : Amb n →L[ℝ] Amb n) (i j : Fin n) :
    spinMatrix (A - B) i j = spinMatrix A i j - spinMatrix B i j := rfl

private theorem plane_expansion {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.transpose = -A) :
    A = ∑ p ∈ planes n, A p.1 p.2 • planeGen p.1 p.2 := by
  classical
  have h := ((LabelBasis.proof Unit n).1 (fun _ => A) (fun _ => hA)).1 ()
  rw [Fintype.sum_prod_type] at h
  simp [unitRot, labelCoeff] at h
  have he : (∑ p : {p : Fin n × Fin n // p.1 < p.2},
      A p.val.1 p.val.2 • planeGen p.val.1 p.val.2) =
      ∑ p ∈ planes n, A p.1 p.2 • planeGen p.1 p.2 := by
    simpa [planes] using (Finset.sum_subtype_eq_sum_filter
      (s := (Finset.univ : Finset (Fin n × Fin n))) (p := fun p => p.1 < p.2)
      (fun p => A p.1 p.2 • planeGen p.1 p.2))
  exact h.trans he

theorem skew_apply_planes {n : ℕ} (A : Amb n →L[ℝ] Amb n) (hA : SpinSkew A)
    (v : Amb n) :
    A v = ∑ p ∈ planes n, spinMatrix A p.1 p.2 • Matrix.toEuclideanLin (planeGen p.1 p.2) v := by
  have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => Matrix.toEuclideanLin M v)
    (plane_expansion (spinMatrix A) (spinMatrix_skew hA))
  simpa only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    show Matrix.toEuclideanLin (spinMatrix A) v = A v from
      DFunLike.congr_fun (Bg.Shortest.spinMatrix_toContinuousLinearMap A) v] using h

private theorem planeMap_skew {n : ℕ} (p : Fin n × Fin n) :
    SpinSkew (Matrix.toEuclideanCLM (𝕜 := ℝ) (planeGen p.1 p.2)) := by
  have hs : star (planeGen p.1 p.2) = -planeGen p.1 p.2 := by
    change (planeGen p.1 p.2).conjTranspose = _
    simp [Matrix.conjTranspose_eq_transpose_of_trivial, planeGen, Matrix.transpose_sub,
      Matrix.transpose_single, neg_sub]
  have h := map_star (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n)) (planeGen p.1 p.2)
  rw [hs, map_neg, ContinuousLinearMap.star_eq_adjoint] at h
  intro u v
  rw [← ContinuousLinearMap.adjoint_inner_right, ← h]
  simp

private theorem plane_score {ι : Type*} [Fintype ι] {n : ℕ}
    (β : ℝ) (c : ι → ι → ℝ) (g : ι → Amb n) (u : ι → Amb n)
    (p : Fin n × Fin n) (f : ι → ℝ) :
    fderiv ℝ (pairPotential β c g) u
        (fun x => f x • Matrix.toEuclideanLin (planeGen p.1 p.2) (u x)) =
      rotScore β c g f (planeGen p.1 p.2) u := by
  let A := Matrix.toEuclideanCLM (𝕜 := ℝ) (planeGen p.1 p.2)
  have hA : ∀ x : ι, SpinSkew (f x • A) := by
    intro x v w
    simp only [smul_apply, real_inner_smul_left, real_inner_smul_right]
    rw [planeMap_skew p v w, mul_neg]
  change fderiv ℝ (pairPotential β c g) u (fun x => (f x • A) (u x)) = _
  rw [Tools.fderiv_pairPotential_skew β c g _ hA]
  simp only [sub_apply, smul_apply, inner_sub_left,
    real_inner_smul_left, real_inner_smul_right, rotScore, RCLike.ofReal_real_eq_id, id_eq]
  have h (x y : ι) :
      f x * ⟪A (u x), u y⟫_ℝ - f y * ⟪A (u x), u y⟫_ℝ =
      (f x - f y) * ⟪A (u x), u y⟫_ℝ := by ring
  change -(β * ((∑ x, ∑ y, c x y *
    (f x * ⟪A (u x), u y⟫_ℝ - f y * ⟪A (u x), u y⟫_ℝ)) / 2 +
    ∑ x, f x * ⟪g x, A (u x)⟫_ℝ)) = _
  simp_rw [h]
  simp only [mul_assoc]
  congr 3
  exact Finset.sum_congr rfl fun x _ => by
    rw [real_inner_comm (A (u x)) (g x)]
    rfl

/-- The variable-generator score is the sum of the coordinate-plane scores. -/
theorem pairPotential_planes {ι : Type*} [Fintype ι] {n : ℕ}
    (β : ℝ) (c : ι → ι → ℝ) (g : ι → Amb n) (u : ι → Amb n)
    (A : ι → Amb n →L[ℝ] Amb n) (hA : ∀ x, SpinSkew (A x)) :
    fderiv ℝ (pairPotential β c g) u (fun x => A x (u x)) =
      ∑ p ∈ planes n, rotScore β c g (fun x => spinMatrix (A x) p.1 p.2)
        (planeGen p.1 p.2) u := by
  have he : (fun x => A x (u x)) =
      ∑ p ∈ planes n, fun x => spinMatrix (A x) p.1 p.2 •
        Matrix.toEuclideanLin (planeGen p.1 p.2) (u x) := by
    funext x
    rw [Finset.sum_apply]
    exact skew_apply_planes (A x) (hA x) (u x)
  rw [he, map_sum]
  exact Finset.sum_congr rfl fun p _ => plane_score β c g u p _

end SigmaModel.ScreenGridRotation
