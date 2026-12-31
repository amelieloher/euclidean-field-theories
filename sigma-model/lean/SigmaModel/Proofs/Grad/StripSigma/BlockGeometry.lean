module

public import SigmaModel.Statements.Grad.WeightParts
public import SigmaModel.Proofs.Grad.StripColumns.Geometry
import SigmaModel.Proofs.Grad.StripColumns.Blocks
import SigmaModel.Proofs.Stiff.PredictionComparison.Blocks
import SigmaModel.Proofs.Compact.Margins.Grid

/-!
# Block comparison geometry for `GradStripSigma` (P2:L3281–3292)

An actual block away from the cuts is an exact translate of the equal-grid
block with the same plane label.
-/

public section

namespace SigmaModel.GradStripSigma

open Compact SigmaModel.Pred SigmaModel.Pred.Distance SigmaModel.Grad
open GradStripColumns

private theorem coord_cut_le {R : ℕ} [NeZero R] (Y : Lattice) (j : Fin 2) :
    cutDistance ((Periods.square R R).proj Y) ≤
      min (Y j % (R : ℤ)).toNat (R-(Y j % (R : ℤ)).toNat) := by
  have h (i : Fin 2) : (Y i : ZMod R).val = (Y i % (R : ℤ)).toNat := by
    have he := ZMod.val_intCast (n := R) (Y i)
    omega
  rw [cutDistance_val]
  change min (min (Y 0 : ZMod R).val (R-(Y 0 : ZMod R).val))
      (min (Y 1 : ZMod R).val (R-(Y 1 : ZMod R).val)) ≤ _
  rw [h 0, h 1]
  fin_cases j
  · exact min_le_left _ _
  · exact min_le_right _ _

theorem cut_le_coarse (g : Grid) (Y : Lattice) :
    cutDistance ((Periods.square g.coarse g.coarse).proj Y) ≤ g.coarse := by
  exact (coord_cut_le Y 0).trans ((min_le_right _ _).trans (Nat.sub_le _ _))

/-- Widths agree for all blocks whose plane parent is strictly inside the cut distance
from the alignment block. -/
theorem aligned_axis {g : Grid} (hg : g.Legal) (Y Z : Lattice) (j : Fin 2)
    (hfar : stepNorm (Z-Y) + g.L < cutDistance ((Periods.square g.coarse g.coarse).proj Y)) :
    GridStrip.wd g (Z j) = g.L ∧
      GridStrip.start g (Z j) = (g.L : ℤ) * Z j + shift g Y j := by
  have hnorm : ((Z-Y) j).natAbs ≤ stepNorm (Z-Y) := by
    unfold stepNorm
    fin_cases j
    · exact Nat.le_add_right _ _
    · exact Nat.le_add_left _ _
  have hnorm' : |Z j - Y j| ≤ (stepNorm (Z-Y) : ℤ) := by
    simpa only [Int.natCast_natAbs, Pi.sub_apply] using
      (show (((Z-Y) j).natAbs : ℤ) ≤ (stepNorm (Z-Y) : ℤ) by exact_mod_cast hnorm)
  have hf : (stepNorm (Z-Y) : ℤ) + g.L <
      (cutDistance ((Periods.square g.coarse g.coarse).proj Y) : ℤ) := by exact_mod_cast hfar
  have hd := GridStrip.regular_of_far hg (m := Y j) (a := Z j) (coord_cut_le Y j)
    (show |Z j - Y j| + (g.L : ℤ) < _ by omega)
  refine ⟨hd.1, ?_⟩
  rw [shift_apply]
  have h := hd.2
  unfold GridStrip.defect at h
  unfold offset
  omega

private theorem start_equal (g : Grid) (hg : g.Legal) (hr : g.remainder = 0) (m : ℤ) :
    GridStrip.start g m = (g.L : ℤ) * m ∧ GridStrip.wd g m = g.L := by
  have h : g.fine = g.L*g.coarse := by
    have hk := hg.2.2.1
    unfold Grid.remainder at hr
    omega
  constructor
  · have he := Int.ediv_mul_add_emod m (g.coarse : ℤ)
    have hn := Int.emod_nonneg m (show (g.coarse : ℤ) ≠ 0 from by
      exact_mod_cast NeZero.ne g.coarse)
    simp only [GridStrip.start, Compact.axisStart, hr, Nat.min_zero, add_zero,
      Nat.cast_mul, h, Int.toNat_of_nonneg hn]
    nlinarith only [congrArg ((g.L : ℤ) * ·) he]
  · simp [GridStrip.wd, Grid.width, hr]

/-- Translate a lifted block to its aligned reference copy. -/
theorem aligned_block_iff {g gb : Grid} (hg : g.Legal) (hgb : gb.Legal)
    (hr : gb.remainder = 0) (hL : gb.L = g.L) (Y Z x : Lattice)
    (hfar : stepNorm (Z-Y) + g.L < cutDistance ((Periods.square g.coarse g.coarse).proj Y)) :
    g.liftIndex x = Z ↔ gb.liftIndex (x - shift g Y) = Z := by
  simp only [funext_iff, Grid.liftIndex]
  apply forall_congr'
  intro j
  rw [GridStrip.liftAxis_eq_iff hg, GridStrip.liftAxis_eq_iff hgb,
    (aligned_axis hg Y Z j hfar).1, (aligned_axis hg Y Z j hfar).2,
    (start_equal gb hgb hr (Z j)).1, (start_equal gb hgb hr (Z j)).2, hL, Pi.sub_apply]
  omega

end SigmaModel.GradStripSigma
