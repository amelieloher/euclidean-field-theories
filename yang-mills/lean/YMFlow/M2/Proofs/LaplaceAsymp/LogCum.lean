module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import YMFlow.Paper.Defs.Formal
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.GCongr
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Fin
public import YMFlow.Lib.Series.Series02
import YMFlow.Lib.Series.Series06
public import YMFlow.Lib.Torus.Torus03

/-!
# `-log(1 + w)` for `w = Σ_{j=1}^n s^j μ_j + O(s^{n+1})`: the coefficients are the cumulant sums
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.LaplaceAsymp

open Finset
open scoped Nat

/-- The coefficient of `s^m` of `-log(1 + Σ_j s^j μ_j)` is the cumulant sum. -/
theorem coef_cum {Ω : Type} (Ex : (Ω → ℝ) → ℝ) (Y : ℕ → Ω → ℝ) {n m : ℕ} (hmn : m ≤ n) :
    ∑ v ∈ range (n + 1), (-1) ^ v / (v : ℝ) * Lib.Torus.compSum (Fin v) n m (fun js => ∏ i, Lib.Series.muC Ex Y (js i)) =
    ∑ v ∈ Icc 1 m, ((-1) ^ (v - 1) / (v ! : ℝ)) *
      sumCompositions v m (fun js => jointCum Ex (fun i ω => Y (js i) ω)) := by
  rw [Lib.Series.cum_identity]
  have h1 : ∑ r ∈ Icc 1 m, (-1) ^ r / (r : ℝ) * sumCompositions r m (fun ks => ∏ i, Lib.Series.muC Ex Y (ks i)) =
      ∑ r ∈ Icc 1 m, (-1) ^ r / (r : ℝ) * Lib.Torus.compSum (Fin r) n m (fun ks => ∏ i, Lib.Series.muC Ex Y (ks i)) :=
    sum_congr rfl fun v _ => by rw [Lib.Torus.sumCompositions_eq, Lib.Torus.compSum_mono le_rfl hmn]
  rw [h1]
  symm
  refine sum_subset (fun v hv => ?_) fun v hv hv' => ?_
  · simp only [mem_Icc, mem_range] at hv ⊢
    omega
  · simp only [mem_Icc, mem_range, not_and, not_le] at hv hv'
    rcases Nat.eq_zero_or_pos v with h0 | h0
    · simp [h0]
    · rw [Lib.Series.compSum_eq_zero fun js h1 h2 => ?_, mul_zero]
      exfalso
      have : ∑ _i : Fin v, 1 ≤ ∑ i, js i := sum_le_sum fun i _ => h1 i
      simp at this
      have := hv' h0
      omega

end YMFlow.M2.Proofs.LaplaceAsymp
