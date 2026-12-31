module

public import SigmaModel.Proofs.Bg.Sphere.Calculus.SphereCalculus
public import Mathlib.Tactic.Module

/-!
# Coordinate sums for the rotation frame

The two coordinate sums used to express the spherical Laplacian in L3381.
-/

public section

namespace SigmaModel.Bg.Harmonics

open Finset

private noncomputable abbrev axis {n : ℕ} (i : Fin n) : Amb n := EuclideanSpace.single i 1

private theorem axis_mem_sphere {n : ℕ} (i : Fin n) : axis i ∈ Metric.sphere (0 : Amb n) 1 := by
  simp [axis, PiLp.norm_single]

private theorem sum_coordinates {n : ℕ} (v : Amb n) : (∑ j, v j • axis j) = v := by
  ext i
  simp [axis, Pi.single_apply]

theorem plane_skew {n : ℕ} (a : RotPlane n) : SpinSkew (planeGenerator a) := by
  intro u v
  simp [planeGenerator, spinGenerator, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, EuclideanSpace.inner_single_left,
    EuclideanSpace.inner_single_right]
  ring

theorem sum_plane_products {n : ℕ} (q : Sph n) (i j : Fin n) :
    (∑ a : RotPlane n, planeGenerator a q i * planeGenerator a q j) =
      (if i = j then 1 else 0) - q.val i * q.val j := by
  have h := (SphereCalculus.proof.{0} n q).1 (axis i)
  have hcoord := congrArg (EuclideanSpace.proj j) h
  simpa [axis, EuclideanSpace.inner_single_right, spinProj, PiLp.single_apply, eq_comm] using hcoord

private theorem plane_square {n : ℕ} (a : RotPlane n) (q : Amb n) :
    planeGenerator a (planeGenerator a q) =
      -(∑ j, inner ℝ (planeGenerator a (axis j)) q • planeGenerator a (axis j)) := by
  have he (j : Fin n) : (planeGenerator a q) j = -inner ℝ (planeGenerator a (axis j)) q := by
    rw [plane_skew, neg_neg]
    simp [axis, EuclideanSpace.inner_single_left]
  conv_lhs => rw [← sum_coordinates (planeGenerator a q)]
  simp only [map_sum, map_smul, map_neg, he, neg_smul, sum_neg_distrib]

theorem sum_plane_squares {n : ℕ} (q : Amb n) :
    (∑ a : RotPlane n, planeGenerator a (planeGenerator a q)) = -((n : ℝ) - 1) • q := by
  simp only [plane_square, sum_neg_distrib]
  rw [Finset.sum_comm]
  have h (j : Fin n) :
      (∑ a : RotPlane n, inner ℝ (planeGenerator a (axis j)) q • planeGenerator a (axis j)) =
        spinProj (axis j) q := (SphereCalculus.proof.{0} n ⟨axis j, axis_mem_sphere j⟩).1 q
  simp only [h, spinProj, axis, EuclideanSpace.inner_single_left, sum_sub_distrib,
    sum_const, card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
    RCLike.conj_to_real, one_mul]
  change -((n : ℝ) • q - ∑ j, q j • axis j) = _
  rw [sum_coordinates]
  module

end SigmaModel.Bg.Harmonics
