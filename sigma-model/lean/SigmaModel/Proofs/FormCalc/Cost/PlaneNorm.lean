module

public import SigmaModel.Defs.Forms
public import SigmaModel.Proofs.Bg.Sphere.Harmonics.Frame

/-!
# Coordinate plane rotation norms

The identity of L4763, using the rotation frame of the sphere.
-/

public section

namespace SigmaModel.FormCalc.Cost

open Bg

/-- The matrix convention for planeGen is opposite to that for planeGenerator. -/
theorem planeGen_eq_neg {n : ℕ} (a : RotPlane n) (v : Amb n) :
    Matrix.toEuclideanLin (planeGen a.1.1 a.1.2) v = -planeGenerator a v := by
  ext k
  change (planeGen a.1.1 a.1.2).mulVec (WithLp.ofLp v) k = _
  rw [planeGen, Matrix.sub_mulVec, Matrix.single_mulVec, Matrix.single_mulVec]
  simp [planeGenerator, spinGenerator, EuclideanSpace.inner_single_left,
    PiLp.single_apply, Function.update_apply]

/-- The sum of squared velocities of the coordinate-plane rotations at a unit spin. -/
theorem sum_planeGen_norm_sq {n : ℕ} (q : Sph n) :
    ∑ a ∈ planes n, ‖Matrix.toEuclideanLin (planeGen a.1 a.2) (q : Amb n)‖ ^ 2 =
      (n : ℝ) - 1 := by
  rw [Finset.sum_subtype (p := fun a : Fin n × Fin n => a.1 < a.2)
    (F := inferInstanceAs (Fintype (RotPlane n))) (planes n) (by intro a; simp [planes])]
  simp only [planeGen_eq_neg, norm_neg, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  rw [Finset.sum_comm]
  simp_rw [pow_two, Harmonics.sum_plane_products q, ite_true, ← pow_two]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  have hq : ∑ i, (q : Amb n) i ^ 2 = 1 := by
    have h : ‖(q : Amb n)‖ ^ 2 = 1 := by simp
    simpa only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs] using h
  rw [hq]

end SigmaModel.FormCalc.Cost
