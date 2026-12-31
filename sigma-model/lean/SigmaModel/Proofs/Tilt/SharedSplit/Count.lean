module

public import SigmaModel.Defs.Tilt.Shared
public import SigmaModel.Proofs.Hist.Omission.Count
public import SigmaModel.Proofs.Hist.RunLaw.Mass

/-!
# The number of attempts of a shared run, for `TiltSharedSplit` (P2:L5679–5693)

A shared run on the labels `S` is admissible for the run on all labels. Hence a supported run
from the input support has at most `budget` attempts, so that each attempt reads a fresh seed.
While only labels of `A` failed, the run on the closed neighbourhood of `A` has at most
a polylogarithm times `|A|` attempts.
-/

public section

open SigmaModel.Compact SigmaModel.Tilt SigmaModel.Hist

namespace SigmaModel.TiltSharedSplit

section run

variable {X Y B J : Type} [Fintype X] [Fintype Y] [Fintype B] [DecidableEq B]
  [Fintype J] [LinearOrder J] {n : ℕ} (d : StepData X Y B J n) {Ω : J → Type}
  (out : ∀ j, State X Y n × Ω j → Unit ⊕ (d.rules j).Mark)
  (S : Finset J) (ω : Seeds J Ω d.budget) (r : State X Y n)

omit [Fintype X] [Fintype Y] [Fintype B] in
theorem nextLabel_mem {p : J → ℝ} {A : Finset J} {j : J} (h : nextLabel p A = some j) :
    j ∈ A := by
  unfold nextLabel at h
  split_ifs at h with hA
  exact Option.some.inj h ▸ hA.choose_spec.1

omit [Fintype X] [Fintype Y] [Fintype B] in
/-- The pending set of a restricted run is contained in that of the run on all labels. -/
theorem pendingAfter_subset (l : List (Attempt d.rules)) :
    pendingAfter d S l ⊆ l.foldl HistoryRunLaw.step S := by
  unfold pendingAfter
  suffices h : ∀ A A' : Finset J, A ⊆ A' →
      l.foldl (fun A a => match a.2 with
        | none => A.erase a.1
        | some _ => A ∪ (neighbours d.rules a.1 ∩ S)) A ⊆ l.foldl HistoryRunLaw.step A' from
    h S S subset_rfl
  induction l with
  | nil => exact fun _ _ h => h
  | cons a l ih =>
    intro A A' h
    refine ih _ _ ?_
    obtain ⟨j, _ | mark⟩ := a
    · exact Finset.erase_subset_erase _ h
    · exact Finset.union_subset_union h Finset.inter_subset_left

omit [Fintype X] [Fintype Y] [Fintype B] in
theorem adm_sharedRun (k : ℕ) : HistoryRunLaw.Adm S (sharedRun d out S ω r k) := by
  induction k with
  | zero => trivial
  | succ k ih =>
    rw [sharedRun]
    split
    · exact ih
    · next j hj =>
      exact (HistoryRunLaw.adm_append _ _ _).mpr
        ⟨ih, pendingAfter_subset d S _ (nextLabel_mem hj)⟩

omit [Fintype X] [Fintype Y] [Fintype B] in
theorem adm_mono {A A' : Finset J} (h : A ⊆ A') (w : List (Attempt d.rules))
    (hw : HistoryRunLaw.Adm A w) : HistoryRunLaw.Adm A' w := by
  induction w generalizing A A' with
  | nil => trivial
  | cons a w ih =>
    refine ⟨h hw.1, ih ?_ hw.2⟩
    obtain ⟨j, _ | mark⟩ := a
    · exact Finset.erase_subset_erase _ h
    · exact Finset.union_subset_union h subset_rfl

omit [Fintype X] [Fintype Y] [Fintype B] in
/-- If an attempt follows the first `k`, then there are exactly `k` earlier attempts. -/
theorem length_sharedRun_of_next (k : ℕ) (j : J)
    (h : nextLabel ω.1 (pendingAfter d S (sharedRun d out S ω r k)) = some j) :
    (sharedRun d out S ω r k).length = k := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    cases hk : nextLabel ω.1 (pendingAfter d S (sharedRun d out S ω r k)) with
    | none =>
      have e : sharedRun d out S ω r (k+1) = sharedRun d out S ω r k := by
        rw [sharedRun]; simp only [hk]
      rw [e, hk] at h
      cases h
    | some i =>
      rw [sharedRun]
      simp only [hk, List.length_append, List.length_singleton, ih i hk]

end run

section bounds

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  {d : StepData X Y (Site R R) J n} {C : ℝ} {P : ℕ} {c₀ cPath : ℝ}

omit [DecidableEq X] [DecidableEq Y] in
/-- A supported admissible word from the input support has at most `budget` letters. -/
theorem length_le_budget (h : RuleProperties d C P c₀ cPath) {r : State X Y n}
    (hr : r ∈ d.inputSupport) {S : Finset J} (w : List (Attempt d.rules))
    (hw : SupportedWord r w) (ha : HistoryRunLaw.Adm S w) : w.length ≤ d.budget :=
  le_trans (Nat.le_add_right _ _)
    (HistoryRunLaw.attempts_le_budget h hr w hw (adm_mono d (Finset.subset_univ S) w ha))

omit [DecidableEq X] [DecidableEq Y] in
/-- While only labels of `A` fail, there are at most `C²|A|` failures (P2:L1762–1767). -/
theorem failures_le (h : RuleProperties d C P c₀ cPath) {r : State X Y n}
    (hr : r ∈ d.inputSupport) (w : List (Attempt d.rules)) (hw : SupportedWord r w)
    (A : Finset J) (hA : failuresOf d w ⊆ A) :
    ((w.filter fun a => a.2.isSome).length : ℝ) ≤ C * C * A.card := by
  classical
  have hC : 0 ≤ C := zero_le_one.trans h.positive.1
  set M := A.biUnion fun j => (d.rules j).moving with hM
  have hsub : (w.filter fun a => a.2.isSome).length ≤
      ∑ x ∈ M, (w.filter fun a => a.2.isSome && decide (x ∈ (d.rules a.1).moving)).length := by
    have key : ∀ l : List (Attempt d.rules), (∀ a ∈ l, a.2.isSome = true → a.1 ∈ A) →
        (l.filter fun a => a.2.isSome).length ≤
          ∑ x ∈ M, (l.filter fun a =>
            a.2.isSome && decide (x ∈ (d.rules a.1).moving)).length := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih =>
        intro hl
        have e : ∀ x, (List.filter (fun a => a.2.isSome && decide (x ∈ (d.rules a.1).moving))
              (a :: l)).length =
            (l.filter fun a => a.2.isSome && decide (x ∈ (d.rules a.1).moving)).length +
              if a.2.isSome = true ∧ x ∈ (d.rules a.1).moving then 1 else 0 := by
          intro x
          rw [List.filter_cons]
          by_cases h1 : a.2.isSome = true <;> by_cases h2 : x ∈ (d.rules a.1).moving <;>
            simp [h1, h2]
        simp only [e, Finset.sum_add_distrib]
        have ih' := ih fun b hb => hl b (List.mem_cons_of_mem _ hb)
        rw [List.filter_cons]
        split
        · next hs =>
          obtain ⟨x, hx⟩ := (h.moving a.1).1
          have hxM : x ∈ M := Finset.mem_biUnion.mpr ⟨a.1, hl a List.mem_cons_self hs, hx⟩
          have h1 : 1 ≤ ∑ x ∈ M,
              (if a.2.isSome = true ∧ x ∈ (d.rules a.1).moving then 1 else 0) := by
            refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hxM)
            simp [hs, hx]
          rw [List.length_cons]
          exact Nat.add_le_add ih' h1
        · exact le_trans ih' (Nat.le_add_right _ _)
    refine key w fun a ha hs => hA ?_
    simp only [failuresOf, List.mem_toFinset, List.mem_map, List.mem_filter]
    exact ⟨a, ⟨ha, hs⟩, rfl⟩
  have hMc : (M.card : ℝ) ≤ A.card * C := by
    calc (M.card : ℝ) ≤ ∑ j ∈ A, ((d.rules j).moving.card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _j ∈ A, C := Finset.sum_le_sum fun j _ => (h.moving j).2
      _ = A.card * C := by rw [Finset.sum_const, nsmul_eq_mul]
  calc ((w.filter fun a => a.2.isSome).length : ℝ)
      ≤ ∑ x ∈ M, ((w.filter fun a =>
          a.2.isSome && decide (x ∈ (d.rules a.1).moving)).length : ℝ) := by
        exact_mod_cast hsub
    _ ≤ ∑ _x ∈ M, C := Finset.sum_le_sum fun x _ => (h.runCount r hr w hw).2 x
    _ = M.card * C := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ A.card * C * C := mul_le_mul_of_nonneg_right hMc hC
    _ = C * C * A.card := by ring

omit [DecidableEq X] [DecidableEq Y] in
/-- While only labels of `A` fail, a supported word on the closed neighbourhood of `A` has at most
`(1 + C²) N |A|` letters, where `N` bounds the number of neighbours of a label. -/
theorem length_le_of_failures (h : RuleProperties d C P c₀ cPath) {r : State X Y n}
    (hr : r ∈ d.inputSupport) (A : Finset J) (w : List (Attempt d.rules))
    (hw : SupportedWord r w) (ha : HistoryRunLaw.Adm (Hist.neighbourhood d.rules A) w)
    (hA : failuresOf d w ⊆ A) (N : ℝ) (hN : ∀ j, ((neighbours d.rules j).card : ℝ) ≤ N) :
    (w.length : ℝ) ≤ (1 + C * C) * N * A.card := by
  have hC : 0 ≤ C := zero_le_one.trans h.positive.1
  have h1 := le_trans (Nat.le_add_right _ _) (HistoryRunLaw.length_add_card_le _ w ha)
  have hsum : ∀ l : List (Attempt d.rules),
      (((l.map fun a => if a.2.isSome then (neighbours d.rules a.1).card else 0).sum : ℕ) : ℝ) ≤
        (l.filter fun a => a.2.isSome).length * N := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.map_cons, List.sum_cons, List.filter_cons, Nat.cast_add]
      by_cases hs : a.2.isSome = true
      · rw [ite_eq_left hs, ite_eq_left hs, List.length_cons, Nat.cast_add_one, add_one_mul,
          add_comm]
        exact add_le_add ih (hN a.1)
      · rw [ite_eq_right hs, ite_eq_right hs, Nat.cast_zero, zero_add]
        exact ih
  have hS : (((Hist.neighbourhood d.rules A).card : ℕ) : ℝ) ≤ A.card * N := by
    calc (((Hist.neighbourhood d.rules A).card : ℕ) : ℝ)
        ≤ ∑ j ∈ A, ((neighbours d.rules j).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _j ∈ A, N := Finset.sum_le_sum fun j _ => hN j
      _ = A.card * N := by rw [Finset.sum_const, nsmul_eq_mul]
  rcases A.eq_empty_or_nonempty with rfl | ⟨j, _⟩
  · have e : Hist.neighbourhood d.rules (∅ : Finset J) = ∅ := rfl
    rw [e] at ha
    cases w with
    | nil => simp
    | cons a w => exact absurd ha.1 (Finset.notMem_empty _)
  have hN0 : 0 ≤ N := le_trans (Nat.cast_nonneg _) (hN j)
  have hf := failures_le h hr w hw A hA
  calc (w.length : ℝ)
      ≤ ((Hist.neighbourhood d.rules A).card : ℝ) +
          (((w.map fun a => if a.2.isSome then (neighbours d.rules a.1).card else 0).sum : ℕ) :
            ℝ) := by exact_mod_cast h1
    _ ≤ A.card * N + C * C * A.card * N :=
        add_le_add hS ((hsum w).trans (mul_le_mul_of_nonneg_right hf hN0))
    _ = (1 + C * C) * N * A.card := by ring

omit [DecidableEq X] [DecidableEq Y] in
/-- A label has polylogarithmically many neighbours. -/
theorem card_neighbours_le_log (h : RuleProperties d C P c₀ cPath) (j : J) :
    ((neighbours d.rules j).card : ℝ) ≤ 82 * C ^ 3 * (1 + Real.log d.b) ^ (2 * P) := by
  have hC : 1 ≤ C := h.positive.1
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  set L := logarithmic C P d.b with hL
  have hlog : 1 ≤ 1 + Real.log d.b := by
    have := Real.log_nonneg h.positive.2.1
    linarith
  have hL1 : 1 ≤ L := one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hlog)
  have hr : (Nat.ceil L : ℝ) ≤ 2 * L := by
    have := Nat.ceil_lt_add_one (zero_le_one.trans hL1)
    linarith
  have h9 : 4 * (Nat.ceil L : ℝ) + 1 ≤ 9 * L := by linarith
  have hsq : (4 * (Nat.ceil L : ℝ) + 1) ^ 2 ≤ (9 * L) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h9 2
  have h1 : 1 ≤ C * L ^ 2 := one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hL1)
  have he : 82 * C ^ 3 * (1 + Real.log d.b) ^ (2 * P) = 82 * C * L ^ 2 := by
    rw [hL]
    unfold logarithmic
    rw [mul_comm 2 P, pow_mul]
    ring
  refine (HistorySiteOmission.card_neighbours_le h j).trans ?_
  rw [← hL, he]
  nlinarith [mul_le_mul_of_nonneg_left hsq hC0]

end bounds

end SigmaModel.TiltSharedSplit
