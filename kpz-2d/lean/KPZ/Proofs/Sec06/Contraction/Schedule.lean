module

public import KPZ.Defs.WeakExpansion

/-! The two parts of the smoothing schedule (Section 6.3). -/

open scoped ENNReal

namespace KPZ.Contraction

public theorem schedule_split {l : ℝ≥0∞} (hl : 1 ≤ l.toReal) {T : ℝ}
    (hT : T ∈ Set.Icc (0 : ℝ) 1) :
    let s := smoothingSchedule l T
    let L := l.toReal ^ 2
    (∀ i, 1 ≤ s i) ∧ StrictMono s ∧ ∃ I : ℕ, L ≤ s I ∧ s I ≤ 2 * L ∧
      (∀ i < I, s i < L) ∧
      (∀ i j, i ≤ j → j ≤ I → s j = 2 ^ (j - i) * s i) ∧
      (∀ i j, I ≤ i → i ≤ j → s j = s i + ((j : ℝ) - i) * L) := by
  dsimp only
  let s := smoothingSchedule l T
  let L := l.toReal ^ 2
  have hL : 1 ≤ L := one_le_pow₀ hl
  have hsstep (i : ℕ) : s (i+1) = s i + min (s i) L := rfl
  have hs (i : ℕ) : (i : ℝ) + 1 ≤ s i := by
    induction i with
    | zero =>
      change (↑(0 : ℕ) : ℝ) + 1 ≤ 1 + T
      rw [Nat.cast_zero]
      linarith only [hT.1]
    | succ i ih =>
      have hi : 1 ≤ min (s i) L := le_min (by linarith only [ih, Nat.cast_nonneg (α := ℝ) i]) hL
      rw [hsstep, Nat.cast_succ]
      linarith only [ih, hi]
  have h1 (i : ℕ) : 1 ≤ s i := by linarith only [hs i, Nat.cast_nonneg (α := ℝ) i]
  have hmono : StrictMono s := strictMono_nat_of_lt_succ fun i => by
    rw [hsstep]
    exact lt_add_of_pos_right _ (zero_lt_one.trans_le (le_min (h1 i) hL))
  obtain ⟨k, hk⟩ := exists_nat_gt L
  have hex : ∃ i, L ≤ s i := ⟨k, hk.le.trans ((le_add_of_nonneg_right zero_le_one).trans (hs k))⟩
  let I := Nat.find hex
  have hI : L ≤ s I := Nat.find_spec hex
  have hbefore (i : ℕ) (hi : i < I) : s i < L := lt_of_not_ge (Nat.find_min hex hi)
  have hI₂ : s I ≤ 2 * L := by
    cases h : I with
    | zero =>
      change 1 + T ≤ 2 * L
      linarith only [hT.2, hL]
    | succ i =>
      have hi := hbefore i (by omega)
      rw [hsstep, min_eq_left hi.le]
      linarith only [hi]
  refine ⟨h1, hmono, I, hI, hI₂, hbefore, ?_, ?_⟩
  · intro i j hij hj
    induction j, hij using Nat.le_induction with
    | base => simp
    | succ j hij ih =>
      have hjI : j < I := by omega
      change s (j + 1) = 2 ^ (j + 1 - i) * s i
      have he : s j = 2 ^ (j-i) * s i := ih hjI.le
      rw [hsstep, min_eq_left (hbefore j hjI).le,
        show j + 1 - i = (j - i) + 1 by omega, pow_succ, he]
      ring
  · intro i j hi hij
    induction j, hij using Nat.le_induction with
    | base => simp
    | succ j hij ih =>
      have hj : L ≤ s j := hI.trans (hmono.monotone (hi.trans hij))
      change s (j + 1) = s i + ((↑(j + 1) : ℝ) - ↑i) * L
      have he : s j = s i + ((j : ℝ) - i) * L := ih
      rw [hsstep, min_eq_right hj, Nat.cast_succ, he]
      ring

end KPZ.Contraction
