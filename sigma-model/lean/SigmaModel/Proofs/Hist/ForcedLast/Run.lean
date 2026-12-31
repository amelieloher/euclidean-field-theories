module

public import SigmaModel.Defs.Hist.Words

/-!
# Greedy runs of labelled words, for `HistoryForcedLast.Stmt`
(P2:L1823–1839, u.hist.termination, u.hist.interleave).

A word of pairs (label, failed) is a greedy run from a pending set when every
letter is the pending label of least priority and the word exhausts the set.
Runs on disjoint closed sets of labels merge, and a run is determined by its
restrictions to these sets.
-/

@[expose] public section

namespace SigmaModel.HistoryForcedLast

variable {J : Type} [LinearOrder J]

/-- The greedy order: priority first, then the fixed label order. -/
def Before (p : J → ℝ) (j k : J) : Prop := p j < p k ∨ (p j = p k ∧ j ≤ k)

theorem before_refl (p : J → ℝ) (j : J) : Before p j j := Or.inr ⟨rfl, le_rfl⟩

theorem before_trans {p : J → ℝ} {i j k : J} (h : Before p i j) (h' : Before p j k) :
    Before p i k := by
  rcases h with h | ⟨h, hl⟩
  · rcases h' with h' | ⟨h', _⟩
    · exact Or.inl (h.trans h')
    · exact Or.inl (h' ▸ h)
  · rcases h' with h' | ⟨h', hl'⟩
    · exact Or.inl (h ▸ h')
    · exact Or.inr ⟨h.trans h', hl.trans hl'⟩

theorem before_total (p : J → ℝ) (j k : J) : Before p j k ∨ Before p k j := by
  rcases lt_trichotomy (p j) (p k) with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases le_total j k with h' | h'
    · exact Or.inl (Or.inr ⟨h, h'⟩)
    · exact Or.inr (Or.inr ⟨h.symm, h'⟩)
  · exact Or.inr (Or.inl h)

theorem before_antisymm {p : J → ℝ} {j k : J} (h : Before p j k) (h' : Before p k j) :
    j = k := by
  rcases h with h | ⟨h, hl⟩
  · rcases h' with h' | ⟨h', _⟩
    · exact absurd (h.trans h') (lt_irrefl _)
    · exact absurd (h' ▸ h) (lt_irrefl _)
  · rcases h' with h' | ⟨_, hl'⟩
    · exact absurd (h ▸ h') (lt_irrefl _)
    · exact le_antisymm hl hl'

/-- The pending set after one letter, for the initial set `S`. -/
def nextSet (N : J → Finset J) (S P : Finset J) (a : J × Bool) : Finset J :=
  if a.2 then P ∪ (N a.1 ∩ S) else P.erase a.1

/-- The greedy run from the pending set `P`, ending with nothing pending. -/
def Run (N : J → Finset J) (p : J → ℝ) (S : Finset J) : Finset J → List (J × Bool) → Prop
  | P, [] => P = ∅
  | P, a :: w => a.1 ∈ P ∧ (∀ k ∈ P, Before p a.1 k) ∧ Run N p S (nextSet N S P a) w

variable {N : J → Finset J} {p : J → ℝ} {S : Finset J}

theorem run_iff (P : Finset J) (w : List (J × Bool)) :
    Run N p S P w ↔
      (∀ i : Fin w.length,
        (w.get i).1 ∈ (w.take i.val).foldl (nextSet N S) P ∧
        ∀ k ∈ (w.take i.val).foldl (nextSet N S) P, Before p (w.get i).1 k) ∧
      w.foldl (nextSet N S) P = ∅ := by
  induction w generalizing P with
  | nil => simp [Run]
  | cons a w ih =>
    have h : (∀ i : Fin (a :: w).length,
        ((a :: w).get i).1 ∈ ((a :: w).take i.val).foldl (nextSet N S) P ∧
        ∀ k ∈ ((a :: w).take i.val).foldl (nextSet N S) P, Before p ((a :: w).get i).1 k) ↔
        (a.1 ∈ P ∧ ∀ k ∈ P, Before p a.1 k) ∧
          ∀ i : Fin w.length,
            (w.get i).1 ∈ (w.take i.val).foldl (nextSet N S) (nextSet N S P a) ∧
            ∀ k ∈ (w.take i.val).foldl (nextSet N S) (nextSet N S P a),
              Before p (w.get i).1 k := Fin.forall_fin_succ (n := w.length)
    rw [Run, ih, h, List.foldl_cons]
    tauto

theorem run_labels {P : Finset J} {w : List (J × Bool)} (h : Run N p S P w) (hP : P ⊆ S) :
    ∀ a ∈ w, a.1 ∈ S := by
  induction w generalizing P with
  | nil => simp
  | cons a w ih =>
    intro b hb
    rcases List.mem_cons.1 hb with rfl | hb
    · exact hP h.1
    · refine ih h.2.2 ?_ b hb
      unfold nextSet
      split
      · exact Finset.union_subset hP Finset.inter_subset_right
      · exact (Finset.erase_subset _ _).trans hP

/-- A run does not depend on the initial set away from the neighbourhoods of failures. -/
theorem run_mono {S' : Finset J} (hSS : S ⊆ S') {P : Finset J} {w : List (J × Bool)}
    (hN : ∀ a ∈ w, a.2 = true → N a.1 ⊆ S) (h : Run N p S P w) : Run N p S' P w := by
  induction w generalizing P with
  | nil => exact h
  | cons a w ih =>
    refine ⟨h.1, h.2.1, ?_⟩
    have e : nextSet N S' P a = nextSet N S P a := by
      unfold nextSet
      split
      · rename_i ha
        have hs := hN a List.mem_cons_self ha
        rw [Finset.inter_eq_left.2 hs, Finset.inter_eq_left.2 (hs.trans hSS)]
      · rfl
    rw [e]
    exact ih (fun b hb => hN b (List.mem_cons_of_mem _ hb)) h.2.2

/-- A run is determined by its restrictions to the sets `D j`, if the labels
outside all of them do not fail. -/
theorem run_unique {A : Type*} (D : A → Finset J) {P : Finset J} {w w' : List (J × Bool)}
    (h : Run N p S P w) (h' : Run N p S P w')
    (hf : ∀ j, w.filter (fun a => decide (a.1 ∈ D j)) =
      w'.filter (fun a => decide (a.1 ∈ D j)))
    (hw : ∀ a ∈ w, (∀ j, a.1 ∉ D j) → a.2 = false)
    (hw' : ∀ a ∈ w', (∀ j, a.1 ∉ D j) → a.2 = false) : w = w' := by
  induction w generalizing P w' with
  | nil =>
    cases w' with
    | nil => rfl
    | cons a' w' =>
      have hP : P = ∅ := h
      have := h'.1
      rw [hP] at this
      exact absurd this (Finset.notMem_empty _)
  | cons a w ih =>
    cases w' with
    | nil =>
      have hP : P = ∅ := h'
      have := h.1
      rw [hP] at this
      exact absurd this (Finset.notMem_empty _)
    | cons a' w' =>
      have h1 : a.1 = a'.1 := before_antisymm (h.2.1 _ h'.1) (h'.2.1 _ h.1)
      have haa : a = a' := by
        by_cases hD : ∃ j, a.1 ∈ D j
        · obtain ⟨j, hj⟩ := hD
          have e := hf j
          rw [List.filter_cons_of_pos (by simpa using hj),
            List.filter_cons_of_pos (by simpa [← h1] using hj)] at e
          exact (List.cons.inj e).1
        · rw [not_exists] at hD
          refine Prod.ext h1 ?_
          rw [hw a List.mem_cons_self hD, hw' a' List.mem_cons_self (h1 ▸ hD)]
      subst haa
      congr 1
      refine ih h.2.2 h'.2.2 (fun j => ?_) (fun b hb => hw b (List.mem_cons_of_mem _ hb))
        (fun b hb => hw' b (List.mem_cons_of_mem _ hb))
      have e := hf j
      by_cases hj : a.1 ∈ D j
      · rw [List.filter_cons_of_pos (by simpa using hj),
          List.filter_cons_of_pos (by simpa using hj)] at e
        exact (List.cons.inj e).2
      · rwa [List.filter_cons_of_neg (by simpa using hj),
          List.filter_cons_of_neg (by simpa using hj)] at e

/-- Each pending occurrence or failed neighbour gives at most one attempt. -/
theorem run_count_le (hself : ∀ j, j ∈ N j) (k : J) {P : Finset J} {w : List (J × Bool)}
    (h : Run N p S P w) :
    w.countP (fun a => decide (a.1 = k)) ≤
      (if k ∈ P then 1 else 0) + w.countP (fun a => a.2 && decide (k ∈ N a.1)) := by
  induction w generalizing P with
  | nil => simp
  | cons a w ih =>
    have := ih h.2.2
    rw [List.countP_cons, List.countP_cons]
    by_cases hak : a.1 = k
    · have hkP : k ∈ P := hak ▸ h.1
      have hkN : k ∈ N a.1 := hak ▸ hself _
      cases ha : a.2
      · have hn : k ∉ nextSet N S P a := by simp [nextSet, ha, hak]
        rw [ite_eq_right hn] at this
        simp only [hak, decide_true, ite_true, ite_eq_left hkP, Bool.false_and,
          Bool.false_eq_true, ite_false, add_zero]
        omega
      · have h1 : (if k ∈ nextSet N S P a then 1 else 0) ≤ 1 := by split <;> omega
        simp only [hak, decide_true, ite_true, ite_eq_left hkP, Bool.true_and,
          show k ∈ N k from hself k]
        omega
    · have h0 : k ∈ nextSet N S P a → k ∈ P ∨ (a.2 && decide (k ∈ N a.1)) = true := by
        unfold nextSet
        cases ha : a.2
        · simp [Finset.mem_erase, Ne.symm hak]
        · simp only [ite_true, Finset.mem_union, Finset.mem_inter, Bool.true_and,
            decide_eq_true_eq]
          exact fun h => h.imp_right And.left
      have h1 : (if k ∈ nextSet N S P a then 1 else 0) ≤
          (if k ∈ P then 1 else 0) + (if (a.2 && decide (k ∈ N a.1)) = true then 1 else 0) := by
        by_cases hk : k ∈ nextSet N S P a
        · rcases h0 hk with h | h
          · rw [ite_eq_left hk, ite_eq_left h]
            omega
          · rw [ite_eq_left hk, ite_eq_left h]
            omega
        · rw [ite_eq_right hk]
          omega
      simp only [hak, decide_false, Bool.false_eq_true, ite_false, add_zero]
      omega

/-- A label next to no failure is attempted exactly once when it is pending. -/
theorem run_count_eq (hself : ∀ j, j ∈ N j) (k : J) {P : Finset J} {w : List (J × Bool)}
    (h : Run N p S P w) (hk : ∀ a ∈ w, a.2 = true → k ∉ N a.1) :
    w.countP (fun a => decide (a.1 = k)) = if k ∈ P then 1 else 0 := by
  induction w generalizing P with
  | nil =>
    have hP : P = ∅ := h
    simp [hP]
  | cons a w ih =>
    have := ih h.2.2 (fun b hb => hk b (List.mem_cons_of_mem _ hb))
    rw [List.countP_cons, this]
    by_cases hak : a.1 = k
    · have hkP : k ∈ P := hak ▸ h.1
      have ha : a.2 = false := by
        cases ha : a.2
        · rfl
        · exact absurd (hak ▸ hself _ : k ∈ N a.1) (hk a List.mem_cons_self ha)
      have hn : k ∉ nextSet N S P a := by simp [nextSet, ha, hak]
      simp [hak, hkP, hn]
    · have h1 : k ∈ nextSet N S P a ↔ k ∈ P := by
        unfold nextSet
        cases ha : a.2
        · simp [Finset.mem_erase, Ne.symm hak]
        · have := hk a List.mem_cons_self ha
          simp [Finset.mem_union, Finset.mem_inter, this]
      simp only [h1, hak, decide_false, Bool.false_eq_true, ite_false, add_zero]

open Classical in
/-- The merge of two words by the greedy order of their heads. -/
noncomputable def mergeRun (p : J → ℝ) (u v : List (J × Bool)) : List (J × Bool) :=
  List.merge u v (fun a b => decide (Before p a.1 b.1))

theorem filter_mergeRun_left (q : J × Bool → Bool) (u v : List (J × Bool))
    (hv : ∀ a ∈ v, q a = false) : (mergeRun p u v).filter q = u.filter q := by
  classical
  unfold mergeRun
  induction u generalizing v with
  | nil =>
    rw [List.nil_merge, List.filter_nil, List.filter_eq_nil_iff]
    simpa using hv
  | cons a u ihu =>
    induction v with
    | nil => rw [List.merge_right]
    | cons b v ihv =>
      rw [List.cons_merge_cons]
      split
      · rw [List.filter_cons, List.filter_cons, ihu (b :: v) hv]
      · rw [List.filter_cons_of_neg (by simp [hv b List.mem_cons_self])]
        exact ihv (fun c hc => hv c (List.mem_cons_of_mem _ hc))

theorem filter_mergeRun_right (q : J × Bool → Bool) (u v : List (J × Bool))
    (hu : ∀ a ∈ u, q a = false) : (mergeRun p u v).filter q = v.filter q := by
  classical
  unfold mergeRun
  induction u generalizing v with
  | nil => rw [List.nil_merge]
  | cons a u ihu =>
    induction v with
    | nil =>
      rw [List.merge_right, List.filter_nil, List.filter_eq_nil_iff]
      simpa only [Bool.not_eq_true] using hu
    | cons b v ihv =>
      rw [List.cons_merge_cons]
      split
      · rw [List.filter_cons_of_neg (by simp [hu a List.mem_cons_self])]
        exact ihu (b :: v) (fun c hc => hu c (List.mem_cons_of_mem _ hc))
      · rw [List.filter_cons, List.filter_cons, ihv]

theorem mem_mergeRun {u v : List (J × Bool)} {a : J × Bool} :
    a ∈ mergeRun p u v ↔ a ∈ u ∨ a ∈ v := by
  classical
  exact List.mem_merge

/-- Runs on disjoint closed sets of labels merge to a run on their union. -/
theorem run_merge {S₁ S₂ : Finset J} (hd : Disjoint S₁ S₂) {P₁ P₂ : Finset J}
    {u v : List (J × Bool)} (h₁ : Run N p S₁ P₁ u) (h₂ : Run N p S₂ P₂ v)
    (hP₁ : P₁ ⊆ S₁) (hP₂ : P₂ ⊆ S₂)
    (hu : ∀ a ∈ u, a.2 = true → N a.1 ⊆ S₁) (hv : ∀ a ∈ v, a.2 = true → N a.1 ⊆ S₂) :
    Run N p (S₁ ∪ S₂) (P₁ ∪ P₂) (mergeRun p u v) := by
  classical
  unfold mergeRun
  induction u generalizing v P₁ P₂ h₂ hv with
  | nil =>
    have e : P₁ = ∅ := h₁
    rw [List.nil_merge, e, Finset.empty_union]
    exact run_mono Finset.subset_union_right hv h₂
  | cons a u ihu =>
    induction v generalizing P₁ P₂ with
    | nil =>
      have e : P₂ = ∅ := h₂
      rw [List.merge_right, e, Finset.union_empty]
      exact run_mono Finset.subset_union_left hu h₁
    | cons b v ihv =>
      rw [List.cons_merge_cons]
      split
      · rename_i hab
        have hab : Before p a.1 b.1 := of_decide_eq_true hab
        refine ⟨Finset.mem_union_left _ h₁.1, fun k hk => ?_, ?_⟩
        · rcases Finset.mem_union.1 hk with hk | hk
          · exact h₁.2.1 k hk
          · exact before_trans hab (h₂.2.1 k hk)
        have e : nextSet N (S₁ ∪ S₂) (P₁ ∪ P₂) a = nextSet N S₁ P₁ a ∪ P₂ := by
          unfold nextSet
          split
          · rename_i ha
            have hs := hu a List.mem_cons_self ha
            rw [Finset.inter_eq_left.2 hs,
              Finset.inter_eq_left.2 (hs.trans Finset.subset_union_left),
              Finset.union_right_comm]
          · have : a.1 ∉ P₂ := fun h =>
              Finset.disjoint_left.1 hd (hP₁ h₁.1) (hP₂ h)
            rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem this]
        rw [e]
        refine ihu h₁.2.2 h₂ ?_ hP₂ (fun c hc => hu c (List.mem_cons_of_mem _ hc)) hv
        unfold nextSet
        split
        · exact Finset.union_subset hP₁ Finset.inter_subset_right
        · exact (Finset.erase_subset _ _).trans hP₁
      · rename_i hab
        have hab : ¬ Before p a.1 b.1 := fun h => hab (decide_eq_true h)
        have hba : Before p b.1 a.1 := (before_total p a.1 b.1).resolve_left hab
        refine ⟨Finset.mem_union_right _ h₂.1, fun k hk => ?_, ?_⟩
        · rcases Finset.mem_union.1 hk with hk | hk
          · exact before_trans hba (h₁.2.1 k hk)
          · exact h₂.2.1 k hk
        have e : nextSet N (S₁ ∪ S₂) (P₁ ∪ P₂) b = P₁ ∪ nextSet N S₂ P₂ b := by
          unfold nextSet
          split
          · rename_i hb
            have hs := hv b List.mem_cons_self hb
            rw [Finset.inter_eq_left.2 hs,
              Finset.inter_eq_left.2 (hs.trans Finset.subset_union_right),
              Finset.union_assoc]
          · have : b.1 ∉ P₁ := fun h =>
              Finset.disjoint_left.1 hd (hP₁ h) (hP₂ h₂.1)
            rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem this]
        rw [e]
        refine ihv h₁ h₂.2.2 hP₁ ?_ (fun c hc => hv c (List.mem_cons_of_mem _ hc))
        unfold nextSet
        split
        · exact Finset.union_subset hP₂ Finset.inter_subset_right
        · exact (Finset.erase_subset _ _).trans hP₂

/-- Merge of a finite family of runs on pairwise disjoint sets. -/
theorem exists_run_family {ι : Type*} [DecidableEq ι] (S : ι → Finset J)
    (w : ι → List (J × Bool)) (hd : Pairwise (Function.onFun Disjoint S))
    (hrun : ∀ i, Run N p (S i) (S i) (w i)) (hN : ∀ i, ∀ a ∈ w i, a.2 = true → N a.1 ⊆ S i)
    (T : Finset ι) :
    ∃ u : List (J × Bool), Run N p (T.biUnion S) (T.biUnion S) u ∧
      (∀ a ∈ u, a.1 ∈ T.biUnion S) ∧ (∀ a ∈ u, a.2 = true → N a.1 ⊆ T.biUnion S) ∧
      ∀ i ∈ T, u.filter (fun a => decide (a.1 ∈ S i)) = w i := by
  have hlab : ∀ i, ∀ a ∈ w i, a.1 ∈ S i := fun i => run_labels (hrun i) le_rfl
  induction T using Finset.induction_on with
  | empty => exact ⟨[], by simp [Run], by simp, by simp, by simp⟩
  | insert i T hi ih =>
    obtain ⟨u, h1, h2, h3, h4⟩ := ih
    have hdT : Disjoint (S i) (T.biUnion S) := by
      rw [Finset.disjoint_biUnion_right]
      exact fun j hj => hd fun h : i = j => hi (h ▸ hj)
    refine ⟨mergeRun p (w i) u, ?_, ?_, ?_, ?_⟩
    · rw [Finset.biUnion_insert]
      exact run_merge hdT (hrun i) h1 le_rfl le_rfl (hN i) h3
    · intro a ha
      rw [Finset.biUnion_insert, Finset.mem_union]
      rcases mem_mergeRun.1 ha with h | h
      · exact Or.inl (hlab i a h)
      · exact Or.inr (h2 a h)
    · intro a ha h
      rw [Finset.biUnion_insert]
      rcases mem_mergeRun.1 ha with h' | h'
      · exact (hN i a h' h).trans Finset.subset_union_left
      · exact (h3 a h' h).trans Finset.subset_union_right
    · intro k hk
      rcases Finset.mem_insert.1 hk with rfl | hk
      · rw [filter_mergeRun_left _ _ _ fun a ha =>
          decide_eq_false fun h => Finset.disjoint_left.1 hdT h (h2 a ha)]
        exact List.filter_eq_self.2 fun a ha => decide_eq_true (hlab k a ha)
      · have hik : Disjoint (S i) (S k) := hd fun h : i = k => hi (h ▸ hk)
        rw [filter_mergeRun_right _ _ _ fun a ha =>
          decide_eq_false fun h => Finset.disjoint_left.1 hik (hlab i a ha) h]
        exact h4 k hk

end SigmaModel.HistoryForcedLast
