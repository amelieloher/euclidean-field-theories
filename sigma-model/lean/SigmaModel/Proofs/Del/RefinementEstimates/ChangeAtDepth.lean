module

public import SigmaModel.Proofs.Del.RefinementEstimates.Change
public import SigmaModel.Proofs.Del.RefinementEstimates.TowerSamples
import SigmaModel.Proofs.Del.RefinementEstimates.Interpolant
import SigmaModel.Proofs.Del.PairedReverse.Tools

/-!
# DelRefinementEstimates: the physical change disk
The change region at either positive depth and its interpolated version, P2:L4419–4422.
-/

public section

namespace SigmaModel.DelRefinementEstimates

open Compact Del

/-- Convert the change ball in lattice units to the spacing notation at this depth. -/
theorem change_at_depth {L k : ℕ} {r : Rules 3 L} {H β : ℝ} {R : ℕ}
    {i : Fin ((r.schedule H β R).J+1)}
    (hki : k ≤ i.val) (o : SiteTower (r.schedule H β R)) (u v : SpinTower (r.schedule H β R))
    {B : ℝ}
    (h : ∀ l : Fin (r.schedule H β R).J, i.val-k ≤ l.val → l.val < i.val →
      agreesOff (ball (o l.castSucc) (Nat.ceil (B*(L : ℝ)^(i.val-l.val))))
        (u l.castSucc) (v l.castSucc)) :
    ∀ j, 1 ≤ j → j ≤ k →
      agreesOff (ball (o (depthLevel i j)) (Nat.ceil (B/meshSpacing L j)))
        (u (depthLevel i j)) (v (depthLevel i j)) := by
  intro j hj hjk
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  let l := depthStep i j (by omega)
  have hl : i.val-l.val = j+1 := by dsimp [l]; omega
  have H := h l (by dsimp [l]; omega) (by dsimp [l]; omega)
  rw [hl] at H
  rw [div_eq_mul_inv, meshSpacing_inv]
  exact H

/-- Agreement outside the expanded physical change disk follows from nodal agreement. -/
theorem affine_agreement {R : ℕ} [NeZero R] {h B rad : ℝ}
    (hh : 0 < h) (hh₁ : h ≤ 1) (hB : 4 ≤ B) (hrad : 0 ≤ rad)
    (hsize : 1000*(rad+10)/h < R)
    (o : Site R R) (u v : Config (Site R R) 3)
    (hag : agreesOff (ball o (Nat.ceil (B/h))) u v) :
    Set.EqOn (affineField h o u) (affineField h o v)
      (joinContRegion (rad+1) \ joinContDisk (2*B+6)) := by
  intro z hz
  have hzin : ‖z‖ < rad+3 := by
    have h : ‖z‖ < rad+1+2 := by
      simpa only [joinContRegion, Metric.mem_ball, dist_zero_right] using hz.1
    linarith only [h]
  have hzout : 2*B+6 < ‖z‖ := by
    simpa only [joinContDisk, Metric.mem_closedBall, dist_zero_right, not_le] using hz.2
  apply affineField_eq_of_agreesOff hh o u v hag z
  · have h := (div_lt_iff₀ hh).mp hsize
    linarith only [h, hh₁, hzin, hrad]
  · have hn := ceil_mul_mesh_le hh (by linarith : 0 ≤ B)
    nlinarith only [hn, hzout, hh₁]

end SigmaModel.DelRefinementEstimates
