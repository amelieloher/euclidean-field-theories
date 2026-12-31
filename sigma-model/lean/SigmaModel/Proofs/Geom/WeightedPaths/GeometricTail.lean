module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! Finite exponential tails, as in P2:L5666 and L5751. -/

public section

namespace SigmaModel

/-- A finite exponential tail is bounded by the full geometric tail. -/
theorem WeightedPaths.sum_Ico_exp_le {c : ℝ} (hc : 0 < c) (H : ℝ) (i t : ℕ) :
    (∑ l ∈ Finset.Ico i t, Real.exp (-c * (H + l))) ≤
      Real.exp (-c * (H + i)) * (1 - Real.exp (-c))⁻¹ := by
  have hq : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hc)
  rw [Finset.sum_Ico_eq_sum_range]
  have hterm (l : ℕ) :
      Real.exp (-c * (H + ((i + l : ℕ) : ℝ))) =
        Real.exp (-c * (H + i)) * Real.exp (-c) ^ l := by
    rw [Nat.cast_add, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
  rw [← tsum_geometric_of_lt_one (Real.exp_nonneg _) hq]
  exact (summable_geometric_of_lt_one (Real.exp_nonneg _) hq).sum_le_tsum _
    (fun l _ => pow_nonneg (Real.exp_nonneg _) l)

end SigmaModel
