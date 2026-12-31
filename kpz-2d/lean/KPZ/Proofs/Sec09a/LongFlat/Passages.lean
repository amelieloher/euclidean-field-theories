module

public import Mathlib.Basic.Real.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Order.Lattice.Nat

/-!
# First passages truncated at the observation cutoff

The first integer `j ≥ 4` at which the height is at least the threshold, with the cap used in
Steps 3 and 5 of the proof of Lemma 9.13.
-/

public section

namespace KPZ.LongFlat

/-- The first passage at level `b`, capped at `M`. -/
@[expose] noncomputable def cappedPassage (g : ℕ → ℝ) (M : ℕ) (b : ℝ) : ℕ :=
  sInf ({j | 4 ≤ j ∧ b ≤ g j} ∪ {M})

private theorem passageSetNonempty (g : ℕ → ℝ) (M : ℕ) (b : ℝ) :
    ({j | 4 ≤ j ∧ b ≤ g j} ∪ {M}).Nonempty := ⟨M, Or.inr rfl⟩

private theorem passageMem (g : ℕ → ℝ) (M : ℕ) (b : ℝ) :
    cappedPassage g M b ∈ ({j | 4 ≤ j ∧ b ≤ g j} ∪ {M}) :=
  Nat.sInf_mem (passageSetNonempty g M b)

theorem cappedPassage_le_cap (g : ℕ → ℝ) (M : ℕ) (b : ℝ) : cappedPassage g M b ≤ M :=
  Nat.sInf_le (Or.inr rfl)

theorem le_cappedPassage {g : ℕ → ℝ} {M k : ℕ} {b : ℝ} (hM : k ≤ M)
    (h : ∀ j : ℕ, 4 ≤ j → j < k → g j < b) : k ≤ cappedPassage g M b := by
  refine le_of_not_gt fun hlt => ?_
  rcases passageMem g M b with ⟨hj, hb⟩ | he
  · exact (h _ hj hlt).not_ge hb
  · exact hlt.not_ge ((show cappedPassage g M b = M from he).symm ▸ hM)

theorem cappedPassage_le_of_hit {g : ℕ → ℝ} {M j : ℕ} {b : ℝ}
    (hj : 4 ≤ j) (hb : b ≤ g j) : cappedPassage g M b ≤ j :=
  Nat.sInf_le (Or.inl ⟨hj, hb⟩)

theorem lt_before_cappedPassage {g : ℕ → ℝ} {M j : ℕ} {b : ℝ}
    (hj : 4 ≤ j) (h : j < cappedPassage g M b) : g j < b :=
  lt_of_not_ge (fun hb => h.not_ge (cappedPassage_le_of_hit hj hb))

theorem cappedPassage_hits {g : ℕ → ℝ} {M : ℕ} {b : ℝ} (h : cappedPassage g M b < M) :
    b ≤ g (cappedPassage g M b) := by
  rcases passageMem g M b with ⟨_, hb⟩ | he
  · exact hb
  · exact (h.ne (show cappedPassage g M b = M from he)).elim

theorem cappedPassage_mono (g : ℕ → ℝ) (M : ℕ) :
    Monotone (cappedPassage g M) := by
  intro b c hbc
  refine le_cappedPassage (cappedPassage_le_cap g M b) fun j hj hj' => ?_
  exact (lt_before_cappedPassage hj hj').trans_le hbc

end KPZ.LongFlat
