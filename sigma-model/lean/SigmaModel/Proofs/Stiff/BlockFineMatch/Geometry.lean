module

public import SigmaModel.Proofs.Compact.MinimumMatch.BlockDistance
public import SigmaModel.Proofs.Moves.FineMatch.Squares
public import SigmaModel.Proofs.Pred.Distance.PlaneGeometry
public import SigmaModel.Proofs.Stiff.GraphGrowth.Blocks
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Grid and torus geometry for `BlockFineMatch` (P2:L973–978, L2440–2450)

Integer forms of the block-distance estimate and the geometry of block origins.
-/

public section

namespace SigmaModel.BlockFineMatch

open Compact FineMatch GluedGraphGrowth
open CompactMinimumComparison (blockOrigin)

/-- A strict fine-distance bound saves one block in the integer block-distance estimate. -/
theorem index_dist_of_lt_mul {g : Grid} (hg : g.Legal) {x y : g.X} {k : ℕ}
    (h : siteDist x y < g.L * k) : siteDist (g.index x) (g.index y) ≤ k + 1 := by
  by_contra! hbad
  have hb : (k : ℝ) + 2 ≤ siteDist (g.index x) (g.index y) := by
    exact_mod_cast (show k + 2 ≤ siteDist (g.index x) (g.index y) by omega)
  have hf : (siteDist x y : ℝ) < (g.L : ℝ) * k := by exact_mod_cast h
  have hl := Pred.Distance.finite_index_dist g hg x y
  have hmul : (g.L : ℝ) * k ≤ g.L * ((siteDist (g.index x) (g.index y) : ℝ) - 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  exact (hf.not_ge) (hmul.trans hl)

/-- The first site in a legal cut block belongs to that block. -/
theorem blockOrigin_index {g : Grid} (hg : g.Legal) (Y : g.Y) :
    g.index (blockOrigin g Y) = Y := by
  have hL : 0 < g.L := by have := hg.2.1; omega
  have hs := CompactGridFacts.start_strict (r := g.remainder) hL
  have hlt (y : ZMod g.coarse) : axisStart g.L g.remainder y.val < g.fine :=
    (hs (ZMod.val_lt y)).trans_eq (CompactGridFacts.axisStart_end hg)
  have hi (y : ZMod g.coarse) : axisIndex g.L g.remainder
      (axisStart g.L g.remainder y.val) = y.val :=
    CompactGridFacts.axisIndex_eq hL le_rfl (hs (Nat.lt_succ_self _))
  unfold blockOrigin Grid.index
  exact Prod.ext
    (by rw [ZMod.val_natCast_of_lt (hlt Y.1), hi, ZMod.natCast_zmod_val])
    (by rw [ZMod.val_natCast_of_lt (hlt Y.2), hi, ZMod.natCast_zmod_val])

/-- Origins in equal or adjacent blocks are at most one maximal block width apart. -/
theorem blockOrigin_dist_le {g : Grid} (hg : g.Legal) {Y Z : g.Y}
    (h : siteDist Y Z ≤ 1) :
    siteDist (blockOrigin g Y) (blockOrigin g Z) ≤ g.L + 1 := by
  refine (CompactMinimumComparison.graph_lipschitz_of_steps (blockOrigin g) (g.L + 1)
    ?_ Y Z).trans ?_
  · intro W j
    rw [Bg.PathGeometry.dist_comm]
    fin_cases j
    · have he : blockOrigin g (W + step g.coarse g.coarse 0) =
          blockOrigin g W + offs g.fine (g.width W.1.val, 0) := by
        apply Prod.ext
        · simpa [blockOrigin, step, offs] using start_cyclic_succ hg W.1
        · simp [blockOrigin, step, offs]
      change siteDist (blockOrigin g (W + step g.coarse g.coarse 0)) (blockOrigin g W) ≤ _
      rw [he]
      exact (siteDist_add_offs_le _ _).trans (by simpa using width_le g W.1.val)
    · have he : blockOrigin g (W + step g.coarse g.coarse 1) =
          blockOrigin g W + offs g.fine (0, g.width W.2.val) := by
        apply Prod.ext
        · simp [blockOrigin, step, offs]
        · simpa [blockOrigin, step, offs] using start_cyclic_succ hg W.2
      change siteDist (blockOrigin g (W + step g.coarse g.coarse 1)) (blockOrigin g W) ≤ _
      rw [he]
      exact (siteDist_add_offs_le _ _).trans (by simpa using width_le g W.2.val)
  · simpa using Nat.mul_le_mul_left (g.L + 1) h

end SigmaModel.BlockFineMatch
