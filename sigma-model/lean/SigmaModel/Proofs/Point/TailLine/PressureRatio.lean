module

public import SigmaModel.Defs.Mass.Periods
public import SigmaModel.Proofs.Model.Literal.PartitionPositive

/-! Area cancellation in the pressure window of L6200–L6207 and L7842. -/

public section

namespace SigmaModel.PointTailLine

/-- A pressure window bounds the partition ratio for a one-coordinate transfer. -/
theorem partition_ratio {n R t t' u w : ℕ}
    [NeZero t] [NeZero t'] [NeZero u] [NeZero w]
    (hn : 1 ≤ n) {β p C : ℝ}
    (hwin : MassPressureWindow n β p C R)
    (ht : 3 ≤ t) (ht' : 3 ≤ t') (hu : 3 ≤ u) (hw : 3 ≤ w)
    (htl : (R : ℝ) / 4 ≤ t) (hth : t ≤ 2 * R)
    (ht'l : (R : ℝ) / 4 ≤ t') (ht'h : t' ≤ 2 * R)
    (hul : (R : ℝ) / 4 ≤ u) (huh : u ≤ 2 * R)
    (hwl : (R : ℝ) / 4 ≤ w) (hwh : w ≤ 2 * R)
    (hsum : t' + u = 2 * t) :
    Real.sqrt (partitionFn β t' w n * partitionFn β u w n) /
      partitionFn β t w n ≤ Real.exp C := by
  have hz := (PartitionPositive.proof n hn β t w).2
  have hz' := (PartitionPositive.proof n hn β t' w).2
  have hzu := (PartitionPositive.proof n hn β u w).2
  have h₁ := (hwin t w ht hw htl hth hwl hwh).1
  have h₂ := (hwin t' w ht' hw ht'l ht'h hwl hwh).2
  have h₃ := (hwin u w hu hw hul huh hwl hwh).2
  unfold excess at h₁ h₂ h₃
  have hs : (t' : ℝ) + u = 2 * t := by exact_mod_cast hsum
  have harea : (t' : ℝ) * w * p + u * w * p = 2 * ((t : ℝ) * w * p) := by
    calc
      _ = ((t' : ℝ) + u) * w * p := by ring
      _ = _ := by rw [hs]; ring
  rw [← Real.exp_log (show 0 < Real.sqrt (partitionFn β t' w n * partitionFn β u w n) /
    partitionFn β t w n from by positivity)]
  apply Real.exp_le_exp.mpr
  rw [Real.log_div (by positivity) hz.ne', Real.log_sqrt (by positivity),
    Real.log_mul hz'.ne' hzu.ne']
  linarith

end SigmaModel.PointTailLine
