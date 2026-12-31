module

public import SigmaModel.Proofs.Del.RefinementEstimates.AdjacentValues
public import SigmaModel.Proofs.Del.RefinementEstimates.PhysicalMesh
import SigmaModel.Proofs.Del.RefinementEstimates.Parent
import SigmaModel.Proofs.Del.RefinementEstimates.Patch
import SigmaModel.Proofs.Del.PairedReverse.Tools

/-!
# DelRefinementEstimates: adjacent values in the tracked region
Combine the nodal prediction error with a reflected coarse sample, P2:L4461–4474.
-/

public section

namespace SigmaModel.DelRefinementEstimates

open Compact Del

/-- The local nodal error and the coarse chord bound give a uniform interpolant error. -/
theorem window_value_increment {g : Grid} (hG : g.Legal) (o : g.Y) {h d E ρ : ℝ}
    (hh : 0 < h) (hd : 0 ≤ d) (u : Config g.X 3) (v : Config g.Y 3)
    {r r' : ℕ} (hR : 4*r+1 ≤ g.coarse) (hr' : r' ≤ g.L*r)
    (hf : Nat.ceil (ρ/h+1)+1 ≤ r') (hc : Nat.ceil (ρ/(h*g.L)+1)+1 ≤ r)
    (hroom : ρ/h+2 ≤ g.L*g.coarse)
    (hv : ∀ e : Bond g.coarse, e.1 ∈ ball o r → chord v e ≤ d)
    (hu : ∀ x ∈ ball (refineCorner g o) r', ‖(u x : Amb 3)-v (g.index x)‖ ≤ E) :
    ∀ z ∈ joinContDisk ρ,
      ‖affineField h (refineCorner g o) u z-affineField (h*g.L) o v z‖ ≤ 4*E+48*d := by
  obtain ⟨V, hV, hch⟩ := exists_chord_extension hR o v hd hv
  intro z hz
  refine adjacent_values hG o hh z u v V ?_ hch ?_ ?_
  · intro i
    have hz' : ‖z‖ ≤ ρ := by simpa only [joinContDisk, Metric.mem_closedBall, dist_zero_right]
      using hz
    rw [abs_div, abs_of_pos hh]
    have h := div_le_div_of_nonneg_right ((PiLp.norm_apply_le z i).trans hz') hh.le
    rw [Real.norm_eq_abs] at h
    linarith only [h, hroom]
  · intro a b ha hb
    dsimp only
    have hx := DelPairedReverse.ball_mono hf
      (corner_mem_ball (refineCorner g o) hh z hz ha hb)
    rw [hV _ (parent_mem_ball hG o r (DelPairedReverse.ball_mono hr' hx))]
    exact hu _ hx
  · intro a b ha hb
    dsimp only
    exact (hV _ (DelPairedReverse.ball_mono hc
      (corner_mem_ball o (mul_pos hh (by have := hG.2.1; positivity)) z hz ha hb))).symm

end SigmaModel.DelRefinementEstimates
