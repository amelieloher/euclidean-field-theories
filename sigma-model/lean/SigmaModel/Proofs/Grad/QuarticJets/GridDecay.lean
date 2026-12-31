module

public import SigmaModel.Proofs.Pred.Distance.GridDistance

/-!
# Passing from site distance to block distance, P2:L2524–2536

The distance bound applies to every legal grid, including the grids used
in `GradQuarticJets`.
-/

public section

namespace SigmaModel.GradQuarticJets

open Compact

/-- Coarse block distance is bounded by fine distance plus the endpoint allowance. -/
theorem block_distance_le (g : Grid) (hg : g.Legal) (x y : g.X) :
    (siteDist (g.index x) (g.index y) : ℝ) ≤ (siteDist x y : ℝ) + 2 := by
  have hd := (CutGridDistance.proof.1 g hg).1 x y
  have hL : (1 : ℝ) ≤ g.L := by exact_mod_cast (show 1 ≤ g.L from le_trans (by decide) hg.2.1)
  have hnonneg : (0 : ℝ) ≤ siteDist x y := Nat.cast_nonneg _
  rcases le_or_gt (siteDist (g.index x) (g.index y) : ℝ) 2 with h | h
  · linarith
  · have hm := mul_le_mul_of_nonneg_right hL (sub_nonneg.mpr h.le)
    rw [one_mul] at hm
    linarith

end SigmaModel.GradQuarticJets
