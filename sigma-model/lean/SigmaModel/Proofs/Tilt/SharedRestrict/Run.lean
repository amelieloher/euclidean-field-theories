module

public import SigmaModel.Defs.Tilt.Shared
public import SigmaModel.Proofs.Hist.RunLaw.Mass

/-!
# The shared run ends within the budget (P2:L1823–1833, L5668–5684)

Basic facts on `sharedRun`, for `TiltSharedRestrict`: the step at the pending label of least
priority, prefixes, support, and termination. From a state of the input support no label of the
full run is pending after `budget` steps (`pending_sharedRun_budget`).
-/

public section

open SigmaModel.Compact SigmaModel.Tilt SigmaModel.Hist

namespace SigmaModel.TiltSharedRestrict

section label
variable {J : Type} [Fintype J] [LinearOrder J]

/-- The next label is the pending label of least priority. -/
theorem least_of_nextLabel {p : J → ℝ} {A : Finset J} {j : J} (h : nextLabel p A = some j) :
    HistoryRunLaw.Least p A j := by
  unfold nextLabel at h
  split at h
  · next he =>
    cases h
    exact he.choose_spec
  · cases h

theorem nextLabel_of_least {p : J → ℝ} {A : Finset J} {j : J}
    (h : HistoryRunLaw.Least p A j) : nextLabel p A = some j := by
  have he : ∃ i ∈ A, ∀ k ∈ A, p i < p k ∨ (p i = p k ∧ i ≤ k) := ⟨j, h.1, h.2⟩
  unfold nextLabel
  rw [dite_eq_left he]
  exact congrArg some (HistoryRunLaw.least_unique he.choose_spec h)

/-- There is no next label only if nothing is pending. -/
theorem eq_empty_of_nextLabel_eq_none {p : J → ℝ} {A : Finset J} (h : nextLabel p A = none) :
    A = ∅ := by
  by_contra hne
  obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image A (fun i => toLex (p i, i))
    (Finset.nonempty_iff_ne_empty.mpr hne)
  have hl : HistoryRunLaw.Least p A j :=
    ⟨hj, fun k hk => Prod.Lex.toLex_le_toLex.mp (hmin k hk)⟩
  rw [nextLabel_of_least hl] at h
  exact Option.some_ne_none j h

end label

variable {X Y B J : Type} [Fintype B] [DecidableEq B] [Fintype J] [LinearOrder J] {n : ℕ}

section run

variable [Fintype X] [Fintype Y] (d : StepData X Y B J n) {Ω : J → Type}
  (out : ∀ j, State X Y n × Ω j → Unit ⊕ (d.rules j).Mark)
  (S : Finset J) (ω : Seeds J Ω d.budget) (r : State X Y n)

/-- The attempt which the shared run makes at the label `j` after the attempts `l`. -/
@[expose] def attemptAt (l : List (Attempt d.rules)) (j : J) : Attempt d.rules :=
  ⟨j, (out j (runState r l,
    ω.2 j (Fin.ofNat (d.budget+1) (attemptsOf d l j)))).getRight?⟩

omit [Fintype B] [Fintype X] [Fintype Y] in
theorem pendingAfter_snoc (l : List (Attempt d.rules)) (a : Attempt d.rules) :
    pendingAfter d S (l ++ [a]) = match a.2 with
      | none => (pendingAfter d S l).erase a.1
      | some _ => pendingAfter d S l ∪ (neighbours d.rules a.1 ∩ S) := by
  obtain ⟨j, _ | mark⟩ := a <;>
    simp only [pendingAfter, List.foldl_append, List.foldl_cons, List.foldl_nil]

omit [Fintype B] [Fintype X] [Fintype Y] in
theorem sharedRun_succ_none {k : ℕ}
    (h : nextLabel ω.1 (pendingAfter d S (sharedRun d out S ω r k)) = none) :
    sharedRun d out S ω r (k+1) = sharedRun d out S ω r k := by
  simp only [sharedRun, h]

omit [Fintype B] [Fintype X] [Fintype Y] in
theorem sharedRun_succ_some {k : ℕ} {j : J}
    (h : nextLabel ω.1 (pendingAfter d S (sharedRun d out S ω r k)) = some j) :
    sharedRun d out S ω r (k+1) =
      sharedRun d out S ω r k ++ [attemptAt d out ω r (sharedRun d out S ω r k) j] := by
  simp only [sharedRun, h, attemptAt]

omit [Fintype B] [Fintype X] [Fintype Y] in
/-- The first attempts of a shared run are a prefix of its later ones. -/
theorem sharedRun_prefix {k m : ℕ} (h : k ≤ m) :
    sharedRun d out S ω r k <+: sharedRun d out S ω r m := by
  induction m, h using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ m _ ih =>
    refine ih.trans ?_
    cases hj : nextLabel ω.1 (pendingAfter d S (sharedRun d out S ω r m)) with
    | none => rw [sharedRun_succ_none d out S ω r hj]
    | some j =>
      rw [sharedRun_succ_some d out S ω r hj]
      exact List.prefix_append _ _

omit [Fintype B] [Fintype X] [Fintype Y] in
/-- A run with nothing pending makes no further attempt. -/
theorem sharedRun_stop {k m : ℕ} (h : k ≤ m)
    (he : pendingAfter d S (sharedRun d out S ω r k) = ∅) :
    sharedRun d out S ω r m = sharedRun d out S ω r k := by
  induction m, h using Nat.le_induction with
  | base => rfl
  | succ m _ ih =>
    refine (sharedRun_succ_none d out S ω r ?_).trans ih
    rw [ih, he]
    cases hj : nextLabel ω.1 (∅ : Finset J) with
    | none => rfl
    | some j => exact absurd (least_of_nextLabel hj).1 (Finset.notMem_empty j)

omit [Fintype B] [Fintype X] [Fintype Y] in
theorem length_sharedRun_le (k : ℕ) : (sharedRun d out S ω r k).length ≤ k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    cases hj : nextLabel ω.1 (pendingAfter d S (sharedRun d out S ω r k)) with
    | none =>
      rw [sharedRun_succ_none d out S ω r hj]
      exact ih.trans (Nat.le_succ k)
    | some j =>
      rw [sharedRun_succ_some d out S ω r hj, List.length_append]
      exact Nat.succ_le_succ ih

omit [Fintype B] [Fintype X] [Fintype Y] in
/-- Unless it has ended, a run has made one attempt at each step. -/
theorem length_eq_or_done (k : ℕ) : (sharedRun d out S ω r k).length = k ∨
    pendingAfter d S (sharedRun d out S ω r k) = ∅ := by
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih =>
    cases hj : nextLabel ω.1 (pendingAfter d S (sharedRun d out S ω r k)) with
    | none =>
      rw [sharedRun_succ_none d out S ω r hj]
      exact Or.inr (eq_empty_of_nextLabel_eq_none hj)
    | some j =>
      refine ih.imp (fun h => ?_) (fun h => ?_)
      · rw [sharedRun_succ_some d out S ω r hj, List.length_append, h]
        rfl
      · have hm := (least_of_nextLabel hj).1
        rw [h] at hm
        exact absurd hm (Finset.notMem_empty j)

omit [Fintype B] [Fintype X] [Fintype Y] in
/-- A mark is drawn only where its density is positive, so the shared run is supported. -/
theorem supportedWord_sharedRun
    (hs : ∀ j r w mark, out j (r,w) = Sum.inr mark → 0 < (d.rules j).fail (r,mark))
    (k : ℕ) : SupportedWord r (sharedRun d out S ω r k) := by
  induction k with
  | zero => exact fun i => i.elim0
  | succ k ih =>
    cases hj : nextLabel ω.1 (pendingAfter d S (sharedRun d out S ω r k)) with
    | none => rwa [sharedRun_succ_none d out S ω r hj]
    | some j =>
      rw [sharedRun_succ_some d out S ω r hj]
      refine HistoryRunLaw.supportedWord_snoc ih ?_
      unfold Supported attemptAt
      split
      · trivial
      · next mark hm =>
        exact subset_closure (hs j _ _ mark (Sum.getRight?_eq_some_iff.mp hm))

omit [Fintype B] [Fintype X] [Fintype Y] in
theorem pendingAfter_univ (l : List (Attempt d.rules)) :
    pendingAfter d Finset.univ l = l.foldl HistoryRunLaw.step Finset.univ := by
  unfold pendingAfter
  congr 1
  funext A a
  obtain ⟨j, _ | mark⟩ := a
  · rfl
  · simp only [HistoryRunLaw.step, Finset.inter_univ]

omit [Fintype B] [Fintype X] [Fintype Y] in
/-- Every attempt of the full run is at a pending label. -/
theorem adm_sharedRun (k : ℕ) :
    HistoryRunLaw.Adm Finset.univ (sharedRun d out Finset.univ ω r k) := by
  induction k with
  | zero => trivial
  | succ k ih =>
    cases hj : nextLabel ω.1
        (pendingAfter d Finset.univ (sharedRun d out Finset.univ ω r k)) with
    | none => rwa [sharedRun_succ_none d out _ ω r hj]
    | some j =>
      rw [sharedRun_succ_some d out _ ω r hj, HistoryRunLaw.adm_append, ← pendingAfter_univ]
      exact ⟨ih, (least_of_nextLabel hj).1⟩

end run

/-- From a state of the input support the full run has ended after `budget` steps
(P2:L1823–1833). -/
theorem pending_sharedRun_budget {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X]
    [DecidableEq Y] [Fintype J] [LinearOrder J] {R n P : ℕ} [NeZero R] {C c₀ cPath : ℝ}
    {d : StepData X Y (Site R R) J n} (h : RuleProperties d C P c₀ cPath) {Ω : J → Type}
    {out : ∀ j, State X Y n × Ω j → Unit ⊕ (d.rules j).Mark}
    (hs : ∀ j r w mark, out j (r,w) = Sum.inr mark → 0 < (d.rules j).fail (r,mark))
    (ω : Seeds J Ω d.budget) {r : State X Y n} (hr : r ∈ d.inputSupport) :
    pendingAfter d Finset.univ (sharedRun d out Finset.univ ω r d.budget) = ∅ := by
  by_contra hne
  have hlen := (length_eq_or_done d out Finset.univ ω r d.budget).resolve_right hne
  have hle := HistoryRunLaw.attempts_le_budget h hr _
    (supportedWord_sharedRun d out Finset.univ ω r hs d.budget)
    (adm_sharedRun d out ω r d.budget)
  rw [← pendingAfter_univ, hlen] at hle
  have hpos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
  omega

end SigmaModel.TiltSharedRestrict
