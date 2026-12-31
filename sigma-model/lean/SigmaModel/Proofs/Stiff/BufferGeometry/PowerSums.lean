module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SumIntegralComparisons

/-! Integral comparison for shifted power sums, used at P2:L3036–3037 and P2:L3482–3485. -/

public section

open scoped Interval

namespace SigmaModel.CompactClockSums

/-- A partial sum of a shifted inverse power is bounded by the initial term and the
integral of the same power from the shift to infinity. -/
theorem sum_range_add_rpow_le {x p : ℝ} (hx : 0 < x) (hp : 1 < p) (N : ℕ) :
    (∑ j ∈ Finset.range (N + 1), (x + j) ^ (-p)) ≤
      x ^ (-p) + x ^ (1 - p) / (p - 1) := by
  have hanti : AntitoneOn (fun t : ℝ => (x + t) ^ (-p)) (Set.Icc 0 (N : ℝ)) := by
    intro u hu v _ huv
    exact Real.rpow_le_rpow_of_nonpos (by linarith [hu.1])
      (add_le_add_right huv x) (by linarith)
  have hsum := AntitoneOn.sum_le_integral_Ico (a := 0) (b := N) (Nat.zero_le N)
    (f := fun t => (x + t) ^ (-p)) (by simpa only [Nat.cast_zero] using hanti)
  rw [← Finset.range_eq_Ico] at hsum
  simp only [Nat.cast_zero] at hsum
  have hzero : (0 : ℝ) ∉ [[0 + x, (N : ℝ) + x]] := by
    rw [Set.uIcc_of_le (by linarith [Nat.cast_nonneg (α := ℝ) N])]
    exact fun h => by linarith [h.1]
  have heval : (∫ t in (0 : ℝ)..(N : ℝ), (x + t) ^ (-p)) ≤ x ^ (1 - p) / (p - 1) := by
    calc
      _ = ∫ t in (0 : ℝ) + x..(N : ℝ) + x, t ^ (-p) := by
        simpa only [add_comm x] using
          intervalIntegral.integral_comp_add_right (a := 0) (b := (N : ℝ))
            (fun t : ℝ => t ^ (-p)) x
      _ = (((N : ℝ) + x) ^ (1 - p) - x ^ (1 - p)) / (-(p - 1)) := by
        rw [integral_rpow (Or.inr ⟨by linarith, hzero⟩), zero_add,
          show -p + 1 = 1 - p by ring, show -(p - 1) = 1 - p by ring]
      _ ≤ _ := by
        rw [div_neg, ← neg_div, neg_sub]
        exact div_le_div_of_nonneg_right
          (sub_le_self _ (Real.rpow_nonneg (by positivity) _)) (by linarith)
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, add_zero]
  rw [add_comm (x ^ (-p))]
  exact add_le_add_left (hsum.trans heval) _

end SigmaModel.CompactClockSums
