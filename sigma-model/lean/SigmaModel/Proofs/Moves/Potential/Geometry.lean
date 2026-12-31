module

public import SigmaModel.Defs.Moves.Reflection
public import SigmaModel.Proofs.Cost.Tuples.Geometry
public import SigmaModel.Proofs.Bg.Lattice.Paths.Geometry

/-! Square origins and distance bounds, P2:L1241–1247, L1600–1604. -/

public section

namespace SigmaModel.MovePotential

open Compact CostTuples Bg Bg.PathGeometry

/-- Distance of a point of an offset square from the reference centre. -/
theorem offset_square_dist {R : ℕ} (y z : Site R R) (a l r : ℕ)
    (ha : a ≤ r) (hl : l ≤ a + r + 1)
    (hz : z ∈ square (y - ((a : ZMod R), (a : ZMod R))) l) :
    siteDist z y ≤ 2 * r := by
  obtain ⟨i, hi, j, hj, h⟩ := mem_square_coords.mp hz
  rw [dist_comm]
  apply (dist_le_of_reduce y z ![(i : ℤ) - a, (j : ℤ) - a] ?_).trans
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have h₁ : ((i : ℤ) - a).natAbs ≤ r := by omega
    have h₂ : ((j : ℤ) - a).natAbs ≤ r := by omega
    omega
  · rw [h]
    apply Prod.ext <;> simp [reduceSite, squareCorner, Int.cast_sub] <;> ring

theorem ball_dist {R : ℕ} {y z : Site R R} {k : ℕ} (hz : z ∈ ball y k) :
    siteDist z y ≤ 2 * k :=
  offset_square_dist y z k (2 * k + 1) k le_rfl (by omega) hz

theorem ball_card_bound {R : ℕ} (y : Site R R) (k : ℕ) :
    (ball y k).card ≤ (2 * k + 1) ^ 2 := by
  unfold ball square
  exact Finset.card_image_le.trans (by simp [pow_two])

/-- Distances at most r imply membership in the coordinate square of radius r. -/
theorem mem_ball_of_dist {R : ℕ} {y z : Site R R} {r : ℕ} (h : siteDist z y ≤ r) :
    z ∈ ball y r := by
  let i := (z.1 - y.1).valMinAbs
  let j := (z.2 - y.2).valMinAbs
  have hi : i.natAbs ≤ r := (Nat.le_add_right _ _).trans h
  have hj : j.natAbs ≤ r := (Nat.le_add_left _ _).trans h
  have hi' : 0 ≤ i + (r : ℤ) := by omega
  have hj' : 0 ≤ j + (r : ℤ) := by omega
  refine mem_square_coords.mpr ⟨(i + r).toNat, by omega, (j + r).toNat, by omega, ?_⟩
  have ci : (((i + r).toNat : ℕ) : ZMod R) = (i : ZMod R) + (r : ZMod R) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hi', Int.cast_add, Int.cast_natCast]
  have cj : (((j + r).toNat : ℕ) : ZMod R) = (j : ZMod R) + (r : ZMod R) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hj', Int.cast_add, Int.cast_natCast]
  apply Prod.ext <;> simp [squareCorner, ci, cj, i, j]

end SigmaModel.MovePotential
