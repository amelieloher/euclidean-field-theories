module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Logarithmic length of the retained first passages

The two telescoping sums and the discard estimate in
Step 5 of the proof of Lemma 9.13.
-/

public section

namespace KPZ.LongFlat

/-- (S_{i+1}) in the paper. -/
@[expose] noncomputable def previousPassageLength (t : ℕ → ℕ) (i : ℕ) : ℝ :=
  Real.log (t (i + 1)) - Real.log (t i)

/-- (L_{i+1}) in the paper. -/
@[expose] noncomputable def flatPassageLength (t : ℕ → ℕ) (i : ℕ) : ℝ :=
  Real.log (t (i + 3)) - Real.log (t (i + 1))

/-- Indices shifted by one, so `0` represents the first eligible index of the paper. -/
@[expose] noncomputable def retainedPassages (t : ℕ → ℕ) (n : ℕ) (ε : ℝ) : Finset ℕ :=
  open Classical in
  (Finset.range n).filter fun i =>
    previousPassageLength t i ≤ 0.55 * flatPassageLength t i ∧ 1 / ε ≤ flatPassageLength t i

theorem sumPreviousPassageLength (t : ℕ → ℕ) (n : ℕ) :
    (∑ i ∈ Finset.range n, previousPassageLength t i) = Real.log (t n) - Real.log (t 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, previousPassageLength]
    ring

theorem sumFlatPassageLength (t : ℕ → ℕ) (n : ℕ) :
    (∑ i ∈ Finset.range n, flatPassageLength t i) =
      Real.log (t (n + 1)) + Real.log (t (n + 2)) - Real.log (t 1) - Real.log (t 2) := by
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, zero_add]
    ring
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, flatPassageLength]
    ring

/-- The two discard criteria lose at most the scaled sum of the preceding lengths and one
minimum-length allowance per index. -/
theorem retainedLengthLower (t : ℕ → ℕ) (n : ℕ) {ε : ℝ} (hε : 0 < ε)
    (ht : Monotone t) (hpos : 0 < t 0) :
    (∑ i ∈ Finset.range n, flatPassageLength t i) -
      (∑ i ∈ Finset.range n, previousPassageLength t i) / 0.55 - (n : ℝ) / ε ≤
      ∑ i ∈ retainedPassages t n ε, flatPassageLength t i := by
  classical
  let R := Finset.range n
  let keep (i : ℕ) := previousPassageLength t i ≤ 0.55 * flatPassageLength t i ∧
    1 / ε ≤ flatPassageLength t i
  have hprev (i : ℕ) : 0 ≤ previousPassageLength t i := by
    refine sub_nonneg.mpr (Real.log_le_log ?_ ?_)
    · exact_mod_cast hpos.trans_le (ht (Nat.zero_le i))
    · exact_mod_cast ht (Nat.le_succ i)
  have hc : ∀ i ∈ R.filter (fun i => ¬ keep i),
      flatPassageLength t i ≤ previousPassageLength t i / 0.55 + 1 / ε := by
    intro i hi
    have hh := (Finset.mem_filter.1 hi).2
    rcases not_and_or.1 hh with h | h
    · have h' : flatPassageLength t i ≤ previousPassageLength t i / 0.55 :=
        (le_div_iff₀ (by norm_num : (0 : ℝ) < 0.55)).2 (by linarith only [lt_of_not_ge h])
      exact h'.trans (le_add_of_nonneg_right (by positivity))
    · exact (lt_of_not_ge h).le.trans (le_add_of_nonneg_left (div_nonneg (hprev i) (by norm_num)))
  have hdiscard :
      (∑ i ∈ R.filter (fun i => ¬ keep i), flatPassageLength t i) ≤
        (∑ i ∈ R, previousPassageLength t i) / 0.55 + (n : ℝ) / ε := by
    calc
      _ ≤ ∑ i ∈ R.filter (fun i => ¬ keep i),
          (previousPassageLength t i / 0.55 + 1 / ε) := Finset.sum_le_sum hc
      _ ≤ ∑ i ∈ R, (previousPassageLength t i / 0.55 + 1 / ε) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun i _ _ => add_nonneg (div_nonneg (hprev i) (by norm_num)) (by positivity))
      _ = _ := by
        simp only [Finset.sum_add_distrib, div_eq_mul_inv, ← Finset.sum_mul, R, Finset.sum_const,
          nsmul_eq_mul, Finset.card_range, one_mul]
  have hpart := Finset.sum_filter_add_sum_filter_not R keep (flatPassageLength t)
  change _ ≤ ∑ i ∈ R.filter keep, flatPassageLength t i
  change _ + _ = ∑ i ∈ Finset.range n, flatPassageLength t i at hpart
  change _ ≤ (∑ i ∈ Finset.range n, previousPassageLength t i) / 0.55 + (n : ℝ) / ε at hdiscard
  linarith only [hdiscard, hpart]

end KPZ.LongFlat
