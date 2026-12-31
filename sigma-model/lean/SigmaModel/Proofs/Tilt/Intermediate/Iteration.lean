module

public import Mathlib.Data.Fin.Basic
public import Mathlib.Basic.ENNReal.BigOperators

/-!
# Weighted iteration for TiltIntermediate (P2:L5661–5664)
At each level the condition is transported to a finite family at the preceding level,
with nonnegative weights whose sum is at most one.
-/

public section

open scoped ENNReal

namespace SigmaModel.TiltIntermediate

/-- Backward expansion of a bound with an additive source at each step. -/
theorem bound_of_weighted_steps {J : ℕ} {X : Fin (J+1) → Type*} {lo hi : Fin (J+1)}
    (hlo : lo ≤ hi) (f : ∀ d, X d → ℝ≥0∞) (e : Fin J → ℝ≥0∞) (B : ℝ≥0∞)
    (hbase : ∀ x, f lo x ≤ B)
    (hstep : ∀ l : Fin J, lo ≤ l.castSucc → l.succ ≤ hi → ∀ x : X l.succ,
      ∃ (m : ℕ) (w : Fin m → ℝ≥0∞) (z : Fin m → X l.castSucc),
        (∑ j, w j) ≤ 1 ∧ f l.succ x ≤ e l + ∑ j, w j * f l.castSucc (z j)) :
    ∀ x, f hi x ≤ B + ∑ l ∈ Finset.univ.filter (fun l : Fin J =>
      lo ≤ l.castSucc ∧ l.succ ≤ hi), e l := by
  classical
  induction hi using Fin.induction with
  | zero =>
    obtain rfl : lo = 0 := le_antisymm hlo (Fin.zero_le lo)
    exact fun x => (hbase x).trans le_self_add
  | succ l ih =>
    by_cases h : lo = l.succ
    · subst lo
      exact fun x => (hbase x).trans le_self_add
    have hl : lo ≤ l.castSucc := Fin.le_castSucc_iff.mpr (lt_of_le_of_ne hlo h)
    have hs : Finset.univ.filter (fun j : Fin J => lo ≤ j.castSucc ∧ j.succ ≤ l.succ) =
        insert l (Finset.univ.filter (fun j : Fin J => lo ≤ j.castSucc ∧ j.succ ≤ l.castSucc)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.le_def, Fin.val_castSucc, Fin.val_succ, Fin.ext_iff] at hl ⊢
      omega
    have hn : l ∉ Finset.univ.filter (fun j : Fin J => lo ≤ j.castSucc ∧ j.succ ≤ l.castSucc) :=
      fun h => (not_le.mpr l.castSucc_lt_succ) (Finset.mem_filter.mp h).2.2
    intro x
    obtain ⟨m, w, z, hw, hx⟩ := hstep l hl le_rfl x
    have hz := ih hl (fun j hj hj' => hstep j hj (hj'.trans l.castSucc_lt_succ.le))
    rw [hs, Finset.sum_insert hn]
    refine hx.trans ?_
    let A := B + ∑ j ∈ Finset.univ.filter (fun j : Fin J =>
      lo ≤ j.castSucc ∧ j.succ ≤ l.castSucc), e j
    calc
      _ ≤ e l + ∑ j : Fin m, w j * A := by
        gcongr with j
        exact hz (z j)
      _ = e l + (∑ j, w j) * A := by rw [Finset.sum_mul]
      _ ≤ e l + 1 * A := by gcongr
      _ = _ := by simp only [A, one_mul]; ac_rfl

end SigmaModel.TiltIntermediate
