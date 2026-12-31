module

public import SigmaModel.Statements.Cal.SimulatorSteps

/-!
# The priority process behind `CalSpread`, P2:L4636–4638
A run of the simulator is a sequential process: the least pending label by priority is attempted,
and its outcome is drawn from the current state on its patch and from the seed of the label and the
attempt index. Such a trace with empty final pending set is determined by the input on the patches
of the selected labels.
-/

@[expose] public section

namespace SigmaModel.CalSpread

open Compact Hist

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R] {d : StepData X Y (Site R R) J n}

noncomputable section

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
lemma mem_neighbours {j k : J} :
    k ∈ neighbours d.rules j ↔ k = j ∨ ((d.rules j).patch ∩ (d.rules k).patch).Nonempty := by
  classical
  rw [neighbours, Finset.mem_insert, Finset.mem_filter, Finset.nonempty_iff_ne_empty]
  simp [adjacent]

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
lemma mem_neighbours_comm {j k : J} :
    k ∈ neighbours d.rules j ↔ j ∈ neighbours d.rules k := by
  rw [mem_neighbours, mem_neighbours, Finset.inter_comm, eq_comm]

/-- The update of the pending set after one attempt, with selection `S`. -/
def pendingStep (d : StepData X Y (Site R R) J n) (S A : Finset J) (a : Attempt d.rules) :
    Finset J :=
  match a.2 with
  | none => A.erase a.1
  | some _ => A ∪ (neighbours d.rules a.1 ∩ S)

/-- The pending set after the attempts `w`. -/
def pend (d : StepData X Y (Site R R) J n) (S : Finset J) (w : List (Attempt d.rules)) :
    Finset J :=
  w.foldl (pendingStep d S) S

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
lemma pend_snoc (S : Finset J) (w : List (Attempt d.rules)) (a : Attempt d.rules) :
    pend d S (w ++ [a]) = pendingStep d S (pend d S w) a := by
  simp [pend, List.foldl_append]

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
lemma pend_subset (S : Finset J) (w : List (Attempt d.rules)) : pend d S w ⊆ S := by
  induction w using List.reverseRecOn with
  | nil => exact Finset.Subset.refl _
  | append_singleton w a ih =>
    rw [pend_snoc]
    unfold pendingStep
    split
    · exact (Finset.erase_subset _ _).trans ih
    · exact Finset.union_subset ih Finset.inter_subset_right

/-- The number of earlier attempts at the label `j`. -/
def tries (d : StepData X Y (Site R R) J n) (w : List (Attempt d.rules)) (j : J) : ℕ :=
  (w.filter fun a => a.1 = j).length

/-- The sites of the patches of the labels in `M`. -/
def patches (d : StepData X Y (Site R R) J n) (M : Finset J) : Finset (Site R R) :=
  M.biUnion fun j => (d.rules j).patch

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
lemma patch_subset_patches {M : Finset J} {j : J} (hj : j ∈ M) :
    (d.rules j).patch ⊆ patches d M :=
  Finset.subset_biUnion_of_mem (fun j => (d.rules j).patch) hj

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
lemma attemptMap_unmoved (hloc : ∀ j, (d.rules j).Local) (a : Attempt d.rules)
    (s : State X Y n) (z : X ⊕ Y) (hz : a.2.isSome → d.blockOf z ∉ (d.rules a.1).moving) :
    joinState (attemptMap a s) z = joinState s z := by
  obtain ⟨j, m⟩ := a
  cases m with
  | none => rfl
  | some mark =>
    have h := hz rfl
    cases z with
    | inl x => exact (hloc j).2.1 s mark x h
    | inr y => exact (hloc j).2.2.1 s mark y h

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
lemma attemptMap_agree (hloc : ∀ j, (d.rules j).Local) (a : Attempt d.rules)
    {V : Finset (Site R R)} (hV : a.2.isSome → (d.rules a.1).patch ⊆ V)
    {s t : State X Y n} (h : d.Agree V s t) :
    d.Agree V (attemptMap a s) (attemptMap a t) := by
  intro z hz
  by_cases hm : a.2.isSome ∧ d.blockOf z ∈ (d.rules a.1).moving
  · obtain ⟨j, m⟩ := a
    cases m with
    | none => simp at hm
    | some mark =>
      have hp := hV rfl
      have hl := (hloc j).2.2.2 s t (fun x hx => h (Sum.inl x) (hp hx))
        (fun y hy => h (Sum.inr y) (hp hy))
      cases z with
      | inl x => exact hl.2.2.1 mark x hm.2
      | inr y => exact hl.2.2.2 mark y hm.2
  · have hn : a.2.isSome → d.blockOf z ∉ (d.rules a.1).moving := fun h1 h2 => hm ⟨h1, h2⟩
    rw [attemptMap_unmoved hloc a s z hn, attemptMap_unmoved hloc a t z hn]
    exact h z hz

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
lemma runState_snoc (s : State X Y n) (w : List (Attempt d.rules)) (a : Attempt d.rules) :
    runState s (w ++ [a]) = attemptMap a (runState s w) := by
  simp [runState, List.foldl_append]

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
lemma runState_unmoved (hloc : ∀ j, (d.rules j).Local) (s : State X Y n)
    (w : List (Attempt d.rules)) (z : X ⊕ Y)
    (hz : ∀ a ∈ w, a.2.isSome → d.blockOf z ∉ (d.rules a.1).moving) :
    joinState (runState s w) z = joinState s z := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w a ih =>
    rw [runState_snoc, attemptMap_unmoved hloc a _ z (hz a (by simp))]
    exact ih fun b hb => hz b (List.mem_append_left _ hb)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
lemma runState_agree (hloc : ∀ j, (d.rules j).Local) {V : Finset (Site R R)}
    (w : List (Attempt d.rules)) (hw : ∀ a ∈ w, (d.rules a.1).patch ⊆ V)
    {s t : State X Y n} (h : d.Agree V s t) :
    d.Agree V (runState s w) (runState t w) := by
  induction w using List.reverseRecOn with
  | nil => exact h
  | append_singleton w a ih =>
    rw [runState_snoc, runState_snoc]
    exact attemptMap_agree hloc a (fun _ => hw a (by simp))
      (ih fun b hb => hw b (List.mem_append_left _ hb))

/-- The data which drive the runs: the order of the labels by priority and the drawn marks. -/
structure Driver (d : StepData X Y (Site R R) J n) where
  prio : J → ℝ
  draw : ∀ j : J, State X Y n → ℕ → Option (d.rules j).Mark
  local_draw : ∀ j s s' k, d.Agree (d.rules j).patch s s' → draw j s k = draw j s' k

/-- `a` is the attempt which follows `w` from the input `r` with selection `S`. -/
def Driver.Next (D : Driver d) (S : Finset J) (r : State X Y n) (w : List (Attempt d.rules))
    (a : Attempt d.rules) : Prop :=
  a.1 ∈ pend d S w ∧
    (∀ k ∈ pend d S w, D.prio a.1 < D.prio k ∨ (D.prio a.1 = D.prio k ∧ a.1 ≤ k)) ∧
    a = ⟨a.1, D.draw a.1 (runState r w) (tries d w a.1)⟩

/-- Every attempt of `l` is the one which follows the attempts before it. -/
def Driver.Legal (D : Driver d) (S : Finset J) (r : State X Y n)
    (l : List (Attempt d.rules)) : Prop :=
  ∀ w a, w ++ [a] <+: l → D.Next S r w a

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
lemma Driver.legal_nil (D : Driver d) (S : Finset J) (r : State X Y n) : D.Legal S r [] := by
  intro w a h
  simp at h

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
lemma Driver.legal_snoc (D : Driver d) {S : Finset J} {r : State X Y n}
    {l : List (Attempt d.rules)} {a : Attempt d.rules} (hl : D.Legal S r l)
    (ha : D.Next S r l a) : D.Legal S r (l ++ [a]) := by
  intro w b h
  rcases List.prefix_concat_iff.1 h with h | h
  · obtain ⟨rfl, hb⟩ := List.append_inj' h rfl
    obtain rfl : b = a := by simpa using hb
    exact ha
  · exact hl w b h

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
lemma Driver.legal_mem (D : Driver d) {S : Finset J} {r : State X Y n}
    {l : List (Attempt d.rules)} (hl : D.Legal S r l) : ∀ a ∈ l, a.1 ∈ S := by
  intro a ha
  obtain ⟨s, t, rfl⟩ := List.mem_iff_append.1 ha
  exact pend_subset S s (hl s a ⟨t, by simp⟩).1

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
/-- Two complete legal traces with inputs which agree on the patches of the selection are
equal. -/
lemma Driver.legal_unique (D : Driver d) (hloc : ∀ j, (d.rules j).Local) {S : Finset J}
    {r r' : State X Y n} (hr : d.Agree (patches d S) r r')
    {l l' : List (Attempt d.rules)} (hl : D.Legal S r l) (hl' : D.Legal S r' l')
    (he : pend d S l = ∅) (he' : pend d S l' = ∅) : l = l' := by
  have key : ∀ m, l.take m = l'.take m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      -- a trace which goes on after the common prefix forces the other one to go on
      have longer : ∀ (s t : State X Y n) (p q : List (Attempt d.rules)), D.Legal S s p →
          pend d S q = ∅ → p.take m = q.take m → m < p.length → m < q.length := by
        intro s t p q hp hq h hm
        by_contra hc
        have h1 := (hp (p.take m) p[m] (by
          rw [List.take_append_getElem hm]; exact List.take_prefix _ _)).1
        rw [h, List.take_of_length_le (not_lt.1 hc), hq] at h1
        simp at h1
      by_cases hm : m < l.length
      · have hm' : m < l'.length := longer r r' l l' hl he' ih hm
        have h1 := hl (l.take m) l[m] (by
          rw [List.take_append_getElem hm]; exact List.take_prefix _ _)
        have h2 := hl' (l'.take m) l'[m] (by
          rw [List.take_append_getElem hm']; exact List.take_prefix _ _)
        rw [← ih] at h2
        have hj : l[m].1 = l'[m].1 := by
          rcases h1.2.1 _ h2.1 with a | ⟨a, a'⟩ <;> rcases h2.2.1 _ h1.1 with b | ⟨b, b'⟩
          · exact absurd (a.trans b) (lt_irrefl _)
          · exact absurd (b ▸ a) (lt_irrefl _)
          · exact absurd (a ▸ b) (lt_irrefl _)
          · exact le_antisymm a' b'
        have hw : ∀ b ∈ l.take m, (d.rules b.1).patch ⊆ patches d S := fun b hb =>
          patch_subset_patches (D.legal_mem hl b (List.mem_of_mem_take hb))
        have hdraw : ∀ j ∈ S, D.draw j (runState r (l.take m)) (tries d (l.take m) j) =
            D.draw j (runState r' (l.take m)) (tries d (l.take m) j) := fun j hjS =>
          D.local_draw _ _ _ _ fun z hz =>
            runState_agree hloc _ hw hr z (patch_subset_patches hjS hz)
        have hnext : l[m] = l'[m] := by
          have e1 := h1.2.2
          have e2 := h2.2.2
          rw [← hj, ← hdraw _ (pend_subset S _ h1.1)] at e2
          exact e1.trans e2.symm
        rw [← List.take_append_getElem hm, ← List.take_append_getElem hm', ih, hnext]
      · have hm' : ¬ m < l'.length := fun h => hm (longer r' r l' l hl' he ih.symm h)
        rw [List.take_of_length_le (by omega : l.length ≤ m + 1),
          List.take_of_length_le (by omega : l'.length ≤ m + 1)]
        rwa [List.take_of_length_le (not_lt.1 hm),
          List.take_of_length_le (not_lt.1 hm')] at ih
  have h := key (max l.length l'.length)
  rwa [List.take_of_length_le (le_max_left _ _),
    List.take_of_length_le (le_max_right _ _)] at h

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
/-- Restriction of a legal trace to a set of labels which no failure outside it touches. -/
lemma Driver.legal_filter (D : Driver d) (hloc : ∀ j, (d.rules j).Local) {S : Finset J}
    {r : State X Y n} (N : Finset J) {l : List (Attempt d.rules)} (hl : D.Legal S r l)
    (hN : ∀ a ∈ l, a.2.isSome → ∀ k ∈ N, a.1 ∈ neighbours d.rules k → a.1 ∈ N) :
    D.Legal (S.filter (· ∈ N)) r (l.filter fun a => a.1 ∈ N) ∧
      pend d (S.filter (· ∈ N)) (l.filter fun a => a.1 ∈ N) = (pend d S l).filter (· ∈ N) ∧
      d.Agree (patches d (S.filter (· ∈ N))) (runState r l)
        (runState r (l.filter fun a => a.1 ∈ N)) := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨D.legal_nil _ _, rfl, fun _ _ => rfl⟩
  | append_singleton l a ih =>
    have ha : D.Next S r l a := hl l a (List.prefix_refl _)
    obtain ⟨h1, h2, h3⟩ := ih (fun w b h => hl w b (h.trans (List.prefix_append _ _)))
      (fun b hb => hN b (List.mem_append_left _ hb))
    have haS : a.1 ∈ S := pend_subset S l ha.1
    by_cases haN : a.1 ∈ N
    · have hf : ((l ++ [a]).filter fun a => a.1 ∈ N) = (l.filter fun a => a.1 ∈ N) ++ [a] := by
        simp [haN]
      have haM : a.1 ∈ S.filter (· ∈ N) := Finset.mem_filter.2 ⟨haS, haN⟩
      have hstate : d.Agree (d.rules a.1).patch (runState r l)
          (runState r (l.filter fun a => a.1 ∈ N)) := fun z hz =>
        h3 z (patch_subset_patches haM hz)
      have htries : tries d (l.filter fun a => a.1 ∈ N) a.1 = tries d l a.1 := by
        unfold tries
        rw [List.filter_filter]
        congr 1
        refine List.filter_congr fun b _ => ?_
        by_cases hb : b.1 = a.1 <;> simp [hb, haN]
      have hnext : D.Next (S.filter (· ∈ N)) r (l.filter fun a => a.1 ∈ N) a := by
        refine ⟨?_, fun k hk => ?_, ?_⟩
        · rw [h2]
          exact Finset.mem_filter.2 ⟨ha.1, haN⟩
        · rw [h2] at hk
          exact ha.2.1 k (Finset.mem_filter.1 hk).1
        · rw [htries, ← D.local_draw _ _ _ _ hstate]
          exact ha.2.2
      refine ⟨hf ▸ D.legal_snoc h1 hnext, ?_, ?_⟩
      · rw [hf, pend_snoc, pend_snoc, h2]
        unfold pendingStep
        split
        · rw [Finset.filter_erase]
        · ext k
          simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_filter]
          tauto
      · rw [hf, runState_snoc, runState_snoc]
        exact attemptMap_agree hloc a (fun _ => patch_subset_patches haM) h3
    · have hf : ((l ++ [a]).filter fun a => a.1 ∈ N) = l.filter fun a => a.1 ∈ N := by
        simp [haN]
      have far : a.2.isSome → ∀ k ∈ N, a.1 ∉ neighbours d.rules k := fun hs k hk h =>
        haN (hN a (by simp) hs k hk h)
      refine ⟨hf ▸ h1, ?_, ?_⟩
      · rw [hf, h2, pend_snoc]
        unfold pendingStep
        split
        · ext k
          simp only [Finset.mem_filter, Finset.mem_erase]
          exact ⟨fun h => ⟨⟨fun e => haN (e ▸ h.2), h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩
        · rename_i mark hmark
          ext k
          simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_inter]
          refine ⟨fun h => ⟨Or.inl h.1, h.2⟩, fun h => ⟨h.1.resolve_right fun hk => ?_, h.2⟩⟩
          refine far (by rw [hmark]; rfl) k h.2 ?_
          exact mem_neighbours_comm.1 hk.1
      · rw [hf, runState_snoc]
        intro z hz
        rw [attemptMap_unmoved hloc a _ z fun hs hm => ?_]
        · exact h3 z hz
        obtain ⟨k, hk, hzk⟩ := Finset.mem_biUnion.1 hz
        refine far hs k (Finset.mem_filter.1 hk).2 ?_
        exact mem_neighbours.2 (Or.inr ⟨_, Finset.mem_inter.2 ⟨hzk, (hloc a.1).1 hm⟩⟩)

end

end SigmaModel.CalSpread
