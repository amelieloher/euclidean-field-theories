module

public import KPZ.Defs.Sec09a.Setting
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Averages over a run of cuts

The sums in the proof of Lemma 9.5 telescope at either end of the run.
-/

open scoped BigOperators

namespace KPZ.SampledIntervalProof

public theorem sum_run_shift (f : ℕ → ℝ) (a n s : ℕ) (hs : s ≤ n) :
    (∑ k ∈ Finset.Ico a (a + n), (f (k + s) - f k)) =
      (∑ k ∈ Finset.Ico (a + n) (a + n + s), f k) -
        ∑ k ∈ Finset.Ico a (a + s), f k := by
  rw [Finset.sum_sub_distrib, Finset.sum_Ico_add']
  have h₁ := Finset.sum_Ico_consecutive f (by omega : a ≤ a + s)
    (by omega : a + s ≤ a + n + s)
  have h₂ := Finset.sum_Ico_consecutive f (by omega : a ≤ a + n)
    (by omega : a + n ≤ a + n + s)
  linarith only [h₁, h₂]

public theorem sum_run_const (a n : ℕ) (c : ℝ) :
    ∑ _k ∈ Finset.Ico a (a + n), c = (n : ℝ) * c := by
  simp only [Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel_left, nsmul_eq_mul]

public theorem runAverage_log_le (a n : ℕ) (hn : 0 < n) {f : ℕ → ℝ}
    (hf : ∀ k ∈ Finset.Ico a (a + n), 0 < f k) :
    runAverage a n (fun k => Real.log (f k)) ≤ Real.log (runAverage a n f) := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hw : (∑ _k ∈ Finset.Ico a (a + n), (n : ℝ)⁻¹) = 1 := by
    rw [sum_run_const, mul_inv_cancel₀ hnR]
  have H := strictConcaveOn_log_Ioi.concaveOn.le_map_sum
    (t := Finset.Ico a (a + n)) (w := fun _ => (n : ℝ)⁻¹)
    (fun _ _ => by positivity) hw hf
  simpa only [smul_eq_mul, ← Finset.mul_sum, runAverage] using H

public theorem cut_run_bounds {N a n s : ℕ} (h : IsCutRun N a n) (hs : 16 * s ≤ N) :
    0 < n ∧ s ≤ n ∧ ∀ k ∈ Finset.Ico a (a + n), 4 ≤ k ∧ k + s + 4 ≤ N := by
  obtain ⟨hN, hn, ha, hab⟩ := h
  refine ⟨by omega, by omega, ?_⟩
  intro k hk
  obtain ⟨hl, hh⟩ := Finset.mem_Ico.1 hk
  omega

end KPZ.SampledIntervalProof
