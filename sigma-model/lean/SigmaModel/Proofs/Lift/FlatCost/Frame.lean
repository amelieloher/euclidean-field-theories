module

public import SigmaModel.Statements.Lift.FlatParts
import SigmaModel.Proofs.Bg.Sphere.ZonalWeighted.Geometry
import SigmaModel.Proofs.Bg.Sphere.Shortest.Rotation

/-!
# Readout in the common frame for LiftFlatCost and LiftFlatPoly (L3881, L3890–L3892)

The tangent coordinates of an input are obtained from its local coordinates and the
coordinates of its parent using the plane rotation.
-/

@[expose] public section

open scoped Matrix RealInnerProductSpace

namespace SigmaModel.LiftFlat

open Bg (spinProj shortestRotation spinMatrix)

noncomputable section

def coordinatesAt {I : Type*} {n : ℕ} (z : I × Fin n → ℝ) (x : I) : Amb n :=
  WithLp.toLp 2 (fun j => z (x, j))

theorem norm_coordinatesAt_le {I : Type*} [Fintype I] {n : ℕ} (z : I × Fin n → ℝ)
    (x : I) : ‖coordinatesAt z x‖ ≤ (n + 1 : ℝ) * ‖z‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [EuclideanSpace.real_norm_sq_eq]
  calc
    _ ≤ ∑ _ : Fin n, ‖z‖ ^ 2 := by
      exact Finset.sum_le_sum fun j _ => by
        have h : ‖z (x, j)‖ ≤ ‖z‖ := norm_le_pi_norm _ _
        change z (x, j) ^ 2 ≤ ‖z‖ ^ 2
        rw [← sq_abs (z (x, j))]
        exact pow_le_pow_left₀ (abs_nonneg _) h _
    _ ≤ ((n + 1 : ℝ) * ‖z‖) ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow]
      gcongr
      have hn : (0 : ℝ) ≤ n := by positivity
      nlinarith

theorem coordinatesAt_frame {X Y : Type} [Fintype X] {n : ℕ}
    (D : LiftChart X Y n) (e : Sph n) (V : Config Y n) (z : X × Fin n → ℝ) (x : X) :
    coordinatesAt (D.commonFrame e V *ᵥ z) x =
      shortestRotation (e : Amb n) (V (D.parent x) : Amb n) (coordinatesAt z x) := by
  classical
  let R := shortestRotation (e : Amb n) (V (D.parent x) : Amb n)
  have hz : coordinatesAt z x = ∑ j : Fin n, z (x, j) • EuclideanSpace.single j 1 := by
    ext j
    simp [coordinatesAt, Pi.single_apply]
  have hR : R (coordinatesAt z x) = ∑ j : Fin n, z (x, j) • R (EuclideanSpace.single j 1) := by
    rw [hz, map_sum]
    simp
  ext i
  change (D.commonFrame e V *ᵥ z) (x, i) = (R (coordinatesAt z x)) i
  rw [hR, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp [LiftChart.commonFrame, spinMatrix, R, mul_comm]

theorem rotation_proj {n : ℕ} (e v : Sph n) (h : -1 < inner ℝ (e : Amb n) (v : Amb n)) (z : Amb n) :
    spinProj v (shortestRotation (e : Amb n) v z) = shortestRotation e v (spinProj e z) := by
  let R := shortestRotation (e : Amb n) v
  obtain ⟨hR, he, _⟩ := Bg.ShortestRotation.proof n e v h
  have hinner : inner ℝ (v : Amb n) (R z) = inner ℝ (e : Amb n) z := by
    have hn : ‖R (e - z)‖ = ‖(e : Amb n) - z‖ := hR _
    rw [map_sub, show R e = (v : Amb n) from he] at hn
    have hh := congrArg (fun x : ℝ => x ^ 2) hn
    dsimp only [R] at hh
    simp only [norm_sub_sq_real, norm_eq_of_mem_sphere, hR] at hh
    linarith
  change spinProj v (R z) = R (spinProj e z)
  simp only [spinProj, hinner, map_sub, map_smul, show R e = (v : Amb n) from he]

theorem rotation_on_tangent {n : ℕ} (e : Sph n) (v z : Amb n)
    (hz : inner ℝ (e : Amb n) z = 0) :
    shortestRotation e v z =
      z - (inner ℝ v z / (1 + inner ℝ (e : Amb n) v)) • ((e : Amb n) + v) := by
  simp [shortestRotation, hz, div_eq_mul_inv, smul_smul, mul_comm]

end

end SigmaModel.LiftFlat
