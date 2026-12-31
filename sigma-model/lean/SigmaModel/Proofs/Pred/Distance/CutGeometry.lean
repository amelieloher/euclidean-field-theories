module

public import SigmaModel.Statements.Pred.Incoming
public import SigmaModel.Proofs.Compact.GridFacts.Intervals

/-! Distance to the periodic cuts, P2:L2440–2457 and P2:L3253–3256. -/

public section

namespace SigmaModel.Pred.Distance

open Compact CompactGridFacts

theorem centered_abs_eq_min {R : ℕ} [NeZero R] (a : ZMod R) :
    a.valMinAbs.natAbs = min a.val (R-a.val) := by
  rw [ZMod.valMinAbs_def_pos]
  have ha := ZMod.val_lt a
  split_ifs with h
  · rw [Int.natAbs_natCast, min_eq_left (by omega)]
  · rw [min_eq_right (by omega)]
    omega

theorem cutDistance_val {R : ℕ} [NeZero R] (x : Site R R) :
    cutDistance x = min (min x.1.val (R-x.1.val)) (min x.2.val (R-x.2.val)) := by
  simp [cutDistance, siteDist, centered_abs_eq_min]

private theorem axis_cut_lower (g : Grid) (hg : g.Legal) (x : ℕ) (Y : ℕ)
    (hY : Y < g.coarse)
    (hx : axisStart g.L g.remainder Y ≤ x)
    (hx' : x < axisStart g.L g.remainder (Y+1)) :
    (g.L : ℝ) * ((min Y (g.coarse-Y) : ℝ)-1) ≤ (min x (g.fine-x) : ℝ) := by
  have hR := axisStart_end hg
  have hmin : min (Y+1) g.remainder ≤ g.remainder := min_le_right _ _
  have hmin' : min Y (g.coarse-Y) ≤ g.coarse-Y := min_le_right _ _
  have hmin'' : min Y (g.coarse-Y) ≤ Y := min_le_left _ _
  have hL : 0 < g.L := by have := hg.2.1; omega
  have hxf : x < g.fine := hx'.trans_le
    (hR ▸ (start_strict (r := g.remainder) hL).monotone (Nat.succ_le_of_lt hY))
  have hside : (g.fine : ℝ) = (g.L : ℝ)*g.coarse + g.remainder := by
    have h := Nat.add_sub_of_le hg.2.2.1
    exact_mod_cast h.symm
  have hl : (g.L : ℝ)*Y ≤ x := by
    have hh : g.L*Y ≤ x := (Nat.le_add_right _ _).trans hx
    exact_mod_cast hh
  have hr : (x : ℝ) ≤ (g.L : ℝ)*(Y+1)+g.remainder := by
    have hh : x ≤ g.L*(Y+1)+g.remainder := hx'.le.trans
      (Nat.add_le_add_left hmin _)
    exact_mod_cast hh
  apply le_min
  · have hh := min_le_left (Y : ℝ) ((g.coarse : ℝ)-Y)
    nlinarith
  · have hh := min_le_right (Y : ℝ) ((g.coarse : ℝ)-Y)
    nlinarith

theorem cutDistance_lower (g : Grid) (hg : g.Legal) (x : g.X) :
    (g.L : ℝ) * ((cutDistance (g.index x) : ℝ)-1) ≤ cutDistance x := by
  have h₀ := partition_index g hg x 0
  have h₁ := partition_index g hg x 1
  simp only [Fin.isValue, ite_true, one_ne_zero, ite_false] at h₀ h₁
  have ha := axis_cut_lower g hg x.1.val (g.index x).1.val
    (ZMod.val_lt _) h₀.1 h₀.2
  have hb := axis_cut_lower g hg x.2.val (g.index x).2.val
    (ZMod.val_lt _) h₁.1 h₁.2
  rw [cutDistance_val, cutDistance_val]
  simp only [Nat.cast_min, Nat.cast_sub (ZMod.val_lt _).le] at ⊢
  apply le_min
  · exact (mul_le_mul_of_nonneg_left (sub_le_sub_right (min_le_left _ _) 1)
      (by positivity)).trans ha
  · exact (mul_le_mul_of_nonneg_left (sub_le_sub_right (min_le_right _ _) 1)
      (by positivity)).trans hb

/-- A coordinate inside its block is at least its distance to the block ends from the cut. -/
theorem offset_cut_lower (g : Grid) (hg : g.Legal) (Y k : ℕ)
    (hY : Y < g.coarse) (hk : k < g.width Y) :
    min k (g.width Y-1-k) ≤
      min (axisStart g.L g.remainder Y+k) (g.fine-(axisStart g.L g.remainder Y+k)) := by
  have hL : 0 < g.L := by have := hg.2.1; omega
  have h := (start_strict (r := g.remainder) hL).monotone (Nat.succ_le_of_lt hY)
  rw [axisStart_end hg, start_succ] at h
  omega

end SigmaModel.Pred.Distance
