module

public import SigmaModel.Proofs.Del.RefinementEstimates.PhysicalMesh
public import SigmaModel.Proofs.Del.RefinementEstimates.Tower
import SigmaModel.Proofs.Compact.Transfer.Spatial
import SigmaModel.Proofs.Cluster.Chains.Distance

/-!
# DelRefinementEstimates: fitting the interior squares
The physical windows in P2:L4419–4428 include the reflected and translated squares.
-/

public section

namespace SigmaModel.DelRefinementEstimates

open Compact Del

/-- The fixed physical interior is retained at every depth. -/
theorem interior_radius {L k s m j p : ℕ} (hL : 0 < L)
    (hp : (p : ℝ)*meshSpacing L j ≤ s) : p ≤ windowRadius L k s m j := by
  have hh := meshSpacing_pos hL j
  have h := (le_div_iff₀ hh).2 hp
  rw [div_eq_mul_inv, meshSpacing_inv, mul_comm] at h
  unfold windowRadius
  exact (Nat.cast_le.mp (by exact_mod_cast h : (p : ℝ) ≤ (L^j*s : ℕ))).trans
    (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))

/-- A square translated by a point in a central disk stays in the larger tracked square. -/
theorem interior_ball {R L k s m j p b : ℕ} [NeZero R] {d : ℝ} (hL : 1 ≤ L)
    (hd : 0 ≤ d) (hsize : 1000*(d+10)+(b : ℝ) ≤ s)
    (o : Site R R) (z : E2) (hz : z ∈ joinContDisk (d+1))
    (hp : (p : ℝ)*meshSpacing L j ≤ 100*(d+10)+1) :
    ball (meshSite o (meshIndex (meshSpacing L j) z)) (2*(p+2)+1+b) ⊆
      ball o (windowRadius L k s m j) := by
  let h := meshSpacing L j
  let t := Nat.ceil ((d+1)/h+1)+1
  let u := meshSite o (meshIndex h z)
  have hh := meshSpacing_pos (by omega : 0 < L) j
  have hh₁ := meshSpacing_le_one hL j
  have ht : u ∈ ball o t := by
    simpa only [Nat.cast_zero, show ((0,0) : ℤ × ℤ) = 0 from rfl, add_zero]
      using corner_mem_ball o hh z hz (a := 0) (b := 0) (by decide) (by decide)
  have hmul : (t : ℝ)*h ≤ d+1+3*h := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ (d+1)/h+1 by positivity)
    have H := mul_lt_mul_of_pos_right h hh
    rw [add_mul, add_mul, div_mul_cancel₀ _ hh.ne', one_mul] at H
    dsimp [t]
    push_cast
    nlinarith only [H]
  have hrad : t+(2*(p+2)+1+b) ≤ windowRadius L k s m j := by
    apply interior_radius (by omega : 0 < L)
    change ((t+(2*(p+2)+1+b) : ℕ) : ℝ)*h ≤ s
    push_cast
    have hb := mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) b) hh₁
    nlinarith only [hsize, hp, hh₁, hb, hmul, hd]
  intro x hx
  rw [CompactTransfer.ball_iff] at hx ht ⊢
  change siteMaxDist u x ≤ 2*(p+2)+1+b at hx
  exact (ScreenChains.maxDist_triangle o u x).trans ((Nat.add_le_add ht hx).trans hrad)

/-- Taking a floor cell at the origin leaves the centre unchanged. -/
theorem mesh_origin {R : ℕ} (o : Site R R) (h : ℝ) : meshSite o (meshIndex h 0) = o := by
  simp only [meshSite, meshIndex, PiLp.zero_apply, zero_div, Int.floor_zero, Int.cast_zero,
    show ((0,0) : Site R R) = 0 from rfl, add_zero]

/-- Common upper bound on the physical side of the second-difference squares. -/
theorem stencil_radius {L j : ℕ} (hL : 1 ≤ L) {d : ℝ} (hd : 0 ≤ d) :
    (Nat.ceil (d/meshSpacing L j) : ℝ)*meshSpacing L j ≤ d+1 :=
  (ceil_mul_mesh_le (meshSpacing_pos (by omega : 0 < L) j) hd).trans
    (by linarith only [meshSpacing_le_one hL j])

end SigmaModel.DelRefinementEstimates
