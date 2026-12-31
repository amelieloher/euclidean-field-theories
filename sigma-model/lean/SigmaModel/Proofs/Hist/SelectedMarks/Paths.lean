module

public import SigmaModel.Proofs.Hist.SelectedMarks.Recursion

/-!
# The integrand of a complete valid word (P2:L1931–1947, `HistorySelectedMarks.Stmt`)

On a list of attempts which follows the schedule, empties the pending set, fails at every
requested index and reaches all of them, the recursive integrand `tail` is the forward density
times the test function at the recorded marks. Attempt indices determine the position.
-/

@[expose] public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist
open scoped ENNReal

namespace SigmaModel.HistorySelectedMarks

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ}
  (d : StepData X Y (Site R R) J n)

/-- The number of attempts at `j` in the list. -/
def hits (j : J) (l : List (Attempt d.rules)) : ℕ := (l.filter fun a => a.1 = j).length

/-- The index of the attempt at position `k`, after the counts `c`. -/
def idx (c : J → ℕ) (l : List (Attempt d.rules)) (k : ℕ) (h : k < l.length) : J × ℕ :=
  ((getElem l k h).1, c (getElem l k h).1 + hits d (getElem l k h).1 (l.take k) + 1)

/-- The marks recorded along a list. -/
def record {t : ℕ} (q : Request (J := J) t) :
    (J → ℕ) → (Fin t → TaggedMark d) → List (Attempt d.rules) → Fin t → TaggedMark d
  | _, y, [] => y
  | c, y, a :: l => record q (bump c a.1) (upd d q c a y) l

/-- The product of the forward factors along a list. -/
noncomputable def weight (F : Finset (J × ℕ)) :
    State X Y n → (J → ℕ) → List (Attempt d.rules) → ℝ≥0∞
  | _, _, [] => 1
  | x, c, a :: l =>
    fac d F x (a.1, c a.1 + 1) a * weight F (attemptMap a x) (bump c a.1) l

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] in
theorem bump_add_hits (c : J → ℕ) (a : Attempt d.rules) (l : List (Attempt d.rules)) (j : J) :
    bump c a.1 j + hits d j l = c j + hits d j (a :: l) := by
  by_cases h : a.1 = j
  · subst h
    simp [bump, hits]
    omega
  · rw [bump, Function.update_of_ne (Ne.symm h)]
    simp [hits, h]

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] in
theorem idx_zero (c : J → ℕ) (a : Attempt d.rules) (l : List (Attempt d.rules))
    (h : 0 < (a :: l).length) : idx d c (a :: l) 0 h = (a.1, c a.1 + 1) := rfl

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] in
theorem idx_succ (c : J → ℕ) (a : Attempt d.rules) (l : List (Attempt d.rules)) (k : ℕ)
    (h : k + 1 < (a :: l).length) :
    idx d c (a :: l) (k + 1) h = idx d (bump c a.1) l k (Nat.lt_of_succ_lt_succ h) :=
  Prod.ext rfl (congrArg (· + 1) (bump_add_hits d c a (l.take k) _).symm)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] in
theorem idx_bump_ne (c : J → ℕ) (a : Attempt d.rules) (l : List (Attempt d.rules)) (k : ℕ)
    (h : k < l.length) : idx d (bump c a.1) l k h ≠ (a.1, c a.1 + 1) := by
  intro he
  obtain ⟨h1, h2⟩ := Prod.ext_iff.mp he
  simp only [idx] at h1 h2
  rw [h1, bump, Function.update_self] at h2
  omega

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] in
theorem idx_injective (c : J → ℕ) (l : List (Attempt d.rules)) (k k' : ℕ) (h : k < l.length)
    (h' : k' < l.length) (he : idx d c l k h = idx d c l k' h') : k = k' := by
  induction l generalizing c k k' with
  | nil => simp at h
  | cons a l ih =>
    cases k with
    | zero =>
      cases k' with
      | zero => rfl
      | succ k' =>
        rw [idx_zero, idx_succ] at he
        exact absurd he.symm (idx_bump_ne d c a l k' _)
    | succ k =>
      cases k' with
      | zero =>
        rw [idx_zero, idx_succ] at he
        exact absurd he (idx_bump_ne d c a l k _)
      | succ k' =>
        rw [idx_succ, idx_succ] at he
        rw [ih _ k k' _ _ he]

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] in
theorem idx_le_hits (c : J → ℕ) (l : List (Attempt d.rules)) (k : ℕ) (h : k < l.length) :
    (idx d c l k h).2 ≤ c (idx d c l k h).1 + hits d (idx d c l k h).1 l := by
  have h1 : hits d (getElem l k h).1 (l.take (k + 1)) =
      hits d (getElem l k h).1 (l.take k) + 1 := by
    simp only [hits, List.take_succ_eq_append_getElem h, List.filter_append, List.length_append,
      List.filter_singleton, decide_true, Bool.cond_true, List.length_singleton]
  have h2 : hits d (getElem l k h).1 (l.take (k + 1)) ≤ hits d (getElem l k h).1 l :=
    ((List.take_sublist _ _).filter _).length_le
  simp only [idx]
  omega

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] in
theorem record_of_ne {t : ℕ} (q : Request (J := J) t) (c : J → ℕ) (y : Fin t → TaggedMark d)
    (l : List (Attempt d.rules)) (i : Fin t) (hn : ∀ k (h : k < l.length), q i ≠ idx d c l k h) :
    record d q c y l i = y i := by
  induction l generalizing c y with
  | nil => rfl
  | cons a l ih =>
    rw [record, ih]
    · exact ite_eq_right (hn 0 (Nat.succ_pos _))
    · intro k h
      have := hn (k + 1) (Nat.succ_lt_succ h)
      rwa [idx_succ] at this

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] in
theorem record_of_eq {t : ℕ} (q : Request (J := J) t) (c : J → ℕ) (y : Fin t → TaggedMark d)
    (l : List (Attempt d.rules)) (i : Fin t) (k : ℕ) (h : k < l.length)
    (he : q i = idx d c l k h) : record d q c y l i = tg d (getElem l k h) := by
  induction l generalizing c y k with
  | nil => simp at h
  | cons a l ih =>
    rw [record]
    cases k with
    | zero =>
      rw [idx_zero] at he
      rw [record_of_ne]
      · exact ite_eq_left he
      · intro k' h' he'
        exact idx_bump_ne d c a l k' h' (he'.symm.trans he)
    | succ k =>
      rw [idx_succ] at he
      exact ih _ _ k _ he

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
/-- On a list which follows the schedule and meets the request, `tail` is the product of the
forward factors times the test function at the recorded marks. -/
theorem tail_eq (F : Finset (J × ℕ)) {t : ℕ} (q : Request (J := J) t) (pr : J → ℝ)
    (S : (Fin t → TaggedMark d) → ℝ≥0∞) (x : State X Y n) (A : Finset J) (c : J → ℕ)
    (y : Fin t → TaggedMark d) (l : List (Attempt d.rules))
    (hleast : ∀ k (h : k < l.length), Least pr ((l.take k).foldl (nxt d) A) (getElem l k h).1)
    (hempty : l.foldl (nxt d) A = ∅)
    (hfail : ∀ k (h : k < l.length), Asked q (idx d c l k h) → (getElem l k h).2.isSome)
    (hdone : ∀ i, (q i).2 ≤ c (q i).1 + hits d (q i).1 l) :
    tail d F q pr S x A c y l = weight d F x c l * S (record d q c y l) := by
  induction l generalizing x A c y with
  | nil =>
    have hD : Done q c := fun i => by simpa [hits] using hdone i
    rw [tail, ite_eq_left (And.intro (show A = ∅ from hempty) hD)]
    simp [weight, record]
  | cons a l ih =>
    have h0 : Least pr A a.1 := hleast 0 (Nat.succ_pos _)
    have h1 : Asked q (a.1, c a.1 + 1) → a.2.isSome := hfail 0 (Nat.succ_pos _)
    rw [tail, ite_eq_left (And.intro h0 h1), weight, record, mul_assoc]
    congr 1
    refine ih _ _ _ _ (fun k h => ?_) hempty (fun k h ha => ?_) (fun i => ?_)
    · exact hleast (k + 1) (Nat.succ_lt_succ h)
    · refine hfail (k + 1) (Nat.succ_lt_succ h) ?_
      rwa [idx_succ]
    · rw [bump_add_hits]
      exact hdone i

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] in
theorem weight_eq_prod (F : Finset (J × ℕ)) (x : State X Y n) (c : J → ℕ)
    (l : List (Attempt d.rules)) :
    weight d F x c l = ∏ i : Fin l.length,
      fac d F (runState x (l.take i.val)) (idx d c l i.val i.isLt) (getElem l i.val i.isLt) := by
  induction l generalizing x c with
  | nil => simp [weight]
  | cons a l ih =>
    rw [weight, ih]
    refine Eq.trans ?_ (Fin.prod_univ_succ (n := l.length) _).symm
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [Fin.val_succ, idx_succ, List.getElem_cons_succ]
    rfl

end SigmaModel.HistorySelectedMarks
