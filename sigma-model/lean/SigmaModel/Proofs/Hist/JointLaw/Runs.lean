module

public import SigmaModel.Defs.Hist.Words
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# p.cpt.history/joint, combinatorics of the pending rule (P2:L1781, L1835–1837)

A run of the pending rule is read on its list of labels and outcomes. A run is
determined by its restrictions to disjoint closed neighbourhoods, and compatible
restricted runs can be interleaved in priority order.
-/

@[expose] public section

namespace SigmaModel.HistoryJointLaw

open SigmaModel.Hist SigmaModel.Compact

noncomputable section

variable {X Y B J : Type} [DecidableEq B] [Fintype J] [LinearOrder J] {n : ℕ}
  {block : X → B} {obsBlock : Y → B}
variable (rules : J → MoveRule X Y B block obsBlock n)

/-- The pending set after one outcome, for a run on the labels `S`. -/
def step (S A : Finset J) (a : J × Bool) : Finset J :=
  if a.2 then A ∪ (neighbours rules a.1 ∩ S) else A.erase a.1

/-- The pending label of least priority, ties broken by the label order. -/
def First (p : J → ℝ) (A : Finset J) (a : J) : Prop :=
  a ∈ A ∧ ∀ k ∈ A, p a < p k ∨ (p a = p k ∧ a ≤ k)

/-- A run to exhaustion of the pending rule on `S`, started at the pending set `A`. -/
def Good (p : J → ℝ) (S : Finset J) : Finset J → List (J × Bool) → Prop
  | A, [] => A = ∅
  | A, a :: L => First p A a.1 ∧ Good p S (step rules S A a) L

omit [Fintype J] in
lemma first_unique {p : J → ℝ} {A : Finset J} {a b : J} (ha : First p A a)
    (hb : First p A b) : a = b := by
  rcases ha.2 b hb.1 with h | ⟨h, hab⟩
  · rcases hb.2 a ha.1 with h' | ⟨h', _⟩
    · exact absurd (h.trans h') (lt_irrefl _)
    · exact absurd (h' ▸ h) (lt_irrefl _)
  · rcases hb.2 a ha.1 with h' | ⟨_, hba⟩
    · exact absurd (h ▸ h') (lt_irrefl _)
    · exact le_antisymm hab hba

omit [Fintype J] in
lemma exists_first (p : J → ℝ) {A : Finset J} (hA : A.Nonempty) : ∃ a, First p A a := by
  obtain ⟨a, ha, h⟩ := Finset.exists_min_image A (fun l => toLex (p l, l)) hA
  exact ⟨a, ha, fun k hk => Prod.Lex.toLex_le_toLex.mp (h k hk)⟩

lemma good_empty {p : J → ℝ} {S : Finset J} {L : List (J × Bool)}
    (h : Good rules p S ∅ L) : L = [] := by
  cases L with
  | nil => rfl
  | cons a L => exact absurd h.1.1 (Finset.notMem_empty _)

lemma step_subset {S A : Finset J} (hA : A ⊆ S) (a : J × Bool) : step rules S A a ⊆ S := by
  unfold step
  split
  · exact Finset.union_subset hA Finset.inter_subset_right
  · exact (Finset.erase_subset _ _).trans hA

lemma good_congr {p q : J → ℝ} {S : Finset J} (h : ∀ l ∈ S, p l = q l)
    {L : List (J × Bool)} : ∀ {A : Finset J}, A ⊆ S →
    (Good rules p S A L ↔ Good rules q S A L) := by
  induction L with
  | nil => intro A _; rfl
  | cons a L ih =>
    intro A hA
    have hfirst : First p A a.1 ↔ First q A a.1 := by
      constructor <;> intro ⟨ha, hk⟩ <;> refine ⟨ha, fun k hkA => ?_⟩
      · rw [← h _ (hA ha), ← h _ (hA hkA)]; exact hk k hkA
      · rw [h _ (hA ha), h _ (hA hkA)]; exact hk k hkA
    exact and_congr hfirst (ih (step_subset rules hA a))

/-- The pending rule read at each position of the list. -/
lemma good_iff (p : J → ℝ) (S : Finset J) (L : List (J × Bool)) :
    ∀ A : Finset J, Good rules p S A L ↔
      (∀ i : Fin L.length, First p ((L.take i).foldl (step rules S) A) (L.get i).1) ∧
        L.foldl (step rules S) A = ∅ := by
  induction L with
  | nil => intro A; simp [Good]
  | cons a L ih =>
    intro A
    rw [Good, ih, ← and_assoc]
    refine and_congr_left' ?_
    change _ ↔ ∀ i : Fin (L.length + 1),
      First p (((a :: L).take i).foldl (step rules S) A) ((a :: L).get i).1
    rw [Fin.forall_fin_succ]
    exact Iff.rfl

/-- Runs with the same restrictions, whose failures lie in the restricted sets,
coincide. -/
lemma good_unique (p : J → ℝ) (S : J → Finset J) {L : List (J × Bool)} :
    ∀ {L' : List (J × Bool)} {A : Finset J},
      Good rules p Finset.univ A L → Good rules p Finset.univ A L' →
      (∀ j, L.filter (fun a => a.1 ∈ S j) = L'.filter (fun a => a.1 ∈ S j)) →
      (∀ a ∈ L, a.2 = true → ∃ j, a.1 ∈ S j) →
      (∀ a ∈ L', a.2 = true → ∃ j, a.1 ∈ S j) → L = L' := by
  induction L with
  | nil =>
    intro L' A h h' _ _ _
    obtain rfl : A = ∅ := h
    exact (good_empty rules h').symm
  | cons a L ih =>
    intro L' A h h' hf hL hL'
    cases L' with
    | nil =>
      obtain rfl : A = ∅ := h'
      exact absurd h.1.1 (Finset.notMem_empty _)
    | cons b L' =>
      have hab : a.1 = b.1 := first_unique h.1 h'.1
      have heq : a = b := by
        by_cases hs : ∃ j, a.1 ∈ S j
        · obtain ⟨j, hj⟩ := hs
          have := hf j
          rw [List.filter_cons_of_pos (by simpa using hj),
            List.filter_cons_of_pos (by simpa [← hab] using hj)] at this
          exact (List.cons.inj this).1
        · refine Prod.ext hab ?_
          have h1 : a.2 = false := by
            cases ha : a.2
            · rfl
            · exact absurd (hL a List.mem_cons_self ha) hs
          have h2 : b.2 = false := by
            cases hb : b.2
            · rfl
            · exact absurd (hab ▸ hL' b List.mem_cons_self hb) hs
          rw [h1, h2]
      subst heq
      refine congrArg _ (ih h.2 h'.2 (fun j => ?_)
        (fun c hc => hL c (List.mem_cons_of_mem _ hc))
        (fun c hc => hL' c (List.mem_cons_of_mem _ hc)))
      have := hf j
      by_cases hj : a.1 ∈ S j
      · rw [List.filter_cons_of_pos (by simpa using hj),
          List.filter_cons_of_pos (by simpa using hj)] at this
        exact (List.cons.inj this).2
      · rwa [List.filter_cons_of_neg (by simpa using hj),
          List.filter_cons_of_neg (by simpa using hj)] at this

/-- Runs on disjoint closed sets, and single successes outside them, interleave. -/
lemma good_merge (p : J → ℝ) (S : J → Finset J)
    (hS : ∀ j k l, l ∈ S j → l ∈ S k → j = k) (N : ℕ) :
    ∀ (T : J → List (J × Bool)) (A : J → Finset J) (U : Finset J),
      (∑ j, (T j).length) + U.card = N →
      (∀ j, ∀ a ∈ T j, a.2 = true → neighbours rules a.1 ⊆ S j) →
      (∀ j, A j ⊆ S j) → (∀ j, Good rules p (S j) (A j) (T j)) →
      (∀ l ∈ U, ∀ j, l ∉ S j) →
      ∃ L, Good rules p Finset.univ (Finset.univ.biUnion A ∪ U) L ∧
        (∀ j, L.filter (fun a => a.1 ∈ S j) = T j) ∧
        (∀ a ∈ L, a.2 = true → ∃ j, a ∈ T j) ∧ L.length = N := by
  induction N using Nat.strong_induction_on with
  | _ N ih => ?_
  intro T A U hN hnb hA hG hU
  rcases (Finset.univ.biUnion A ∪ U).eq_empty_or_nonempty with hP | hP
  · have hAe : ∀ j, A j = ∅ := fun j => Finset.subset_empty.mp <|
      (Finset.subset_biUnion_of_mem A (Finset.mem_univ j)).trans
        (hP ▸ Finset.subset_union_left)
    have hTe : ∀ j, T j = [] := fun j => good_empty rules (hAe j ▸ hG j)
    have hUe : U = ∅ := Finset.subset_empty.mp (hP ▸ Finset.subset_union_right)
    refine ⟨[], hP, fun j => by simp [hTe j], by simp, ?_⟩
    simp [← hN, hTe, hUe]
  · obtain ⟨a, ha⟩ := exists_first p hP
    rcases Finset.mem_union.mp ha.1 with haA | haU
    · obtain ⟨j₀, -, haj⟩ := Finset.mem_biUnion.mp haA
      have haS : a ∈ S j₀ := hA j₀ haj
      obtain ⟨b, t, hT⟩ : ∃ b t, T j₀ = b :: t := by
        cases h : T j₀ with
        | nil =>
          have hg := hG j₀
          rw [h] at hg
          exact absurd (show a ∈ (∅ : Finset J) from hg ▸ haj) (Finset.notMem_empty _)
        | cons b t => exact ⟨b, t, rfl⟩
      have hg := hG j₀
      rw [hT] at hg
      have hba : b.1 = a := first_unique hg.1 ⟨haj, fun k hk => ha.2 k <|
        Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨j₀, Finset.mem_univ _, hk⟩)⟩
      let T' := Function.update T j₀ t
      let A' := Function.update A j₀ (step rules (S j₀) (A j₀) b)
      have hsum : (∑ j, (T' j).length) + U.card + 1 = N := by
        have h1 : (fun j => (T' j).length) =
            Function.update (fun j => (T j).length) j₀ t.length := by
          funext j
          exact Function.apply_update (fun _ l => List.length l) T j₀ t j
        rw [h1, Finset.sum_update_of_mem (Finset.mem_univ _), ← hN,
          Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ j₀)
            (fun j => (T j).length), hT, List.length_cons]
        omega
      have hsub : ∀ j, ∀ c ∈ T' j, c ∈ T j := by
        intro j c hc
        by_cases hj : j = j₀
        · subst hj
          simp only [T', Function.update_self] at hc
          rw [hT]; exact List.mem_cons_of_mem _ hc
        · simpa only [T', Function.update_of_ne hj] using hc
      obtain ⟨L, hL, hfil, hmem, hlen⟩ := ih _ (by omega : _ < N) T' A' U rfl
        (fun j c hc => hnb j c (hsub j c hc))
        (fun j => by
          by_cases hj : j = j₀
          · subst hj
            simp only [A', Function.update_self]
            exact step_subset rules (hA _) _
          · simpa only [A', Function.update_of_ne hj] using hA j)
        (fun j => by
          by_cases hj : j = j₀
          · subst hj
            simp only [A', T', Function.update_self]
            exact hg.2
          · simpa only [A', T', Function.update_of_ne hj] using hG j)
        hU
      have hother : ∀ j, j ≠ j₀ → a ∉ S j := fun j hj h => hj (hS _ _ _ h haS)
      have hstep : step rules Finset.univ (Finset.univ.biUnion A ∪ U) b =
          Finset.univ.biUnion A' ∪ U := by
        unfold step
        cases hb : b.2 with
        | true =>
          have hn : neighbours rules b.1 ⊆ S j₀ := hnb j₀ b (hT ▸ List.mem_cons_self) hb
          have hA' : A' j₀ = A j₀ ∪ neighbours rules b.1 := by
            simp only [A', Function.update_self, step, hb, ite_true,
              Finset.inter_eq_left.mpr hn]
          simp only [ite_true, Finset.inter_univ]
          ext l
          simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
          constructor
          · rintro ((⟨j, hj⟩ | h) | h)
            · by_cases hjj : j = j₀
              · subst hjj
                exact Or.inl ⟨j, hA' ▸ Finset.mem_union_left _ hj⟩
              · exact Or.inl ⟨j, by simpa only [A', Function.update_of_ne hjj] using hj⟩
            · exact Or.inr h
            · exact Or.inl ⟨j₀, hA' ▸ Finset.mem_union_right _ h⟩
          · rintro (⟨j, hj⟩ | h)
            · by_cases hjj : j = j₀
              · subst hjj
                rw [hA'] at hj
                rcases Finset.mem_union.mp hj with h | h
                · exact Or.inl (Or.inl ⟨j, h⟩)
                · exact Or.inr h
              · exact Or.inl (Or.inl ⟨j,
                  by simpa only [A', Function.update_of_ne hjj] using hj⟩)
            · exact Or.inl (Or.inr h)
        | false =>
          have hA' : A' j₀ = (A j₀).erase a := by
            simp only [A', Function.update_self, step, hb, Bool.false_eq_true, ite_false, hba]
          have haU : a ∉ U := fun h => hU a h j₀ haS
          simp only [Bool.false_eq_true, ite_false, hba]
          ext l
          simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ,
            true_and]
          constructor
          · rintro ⟨hla, ⟨j, hj⟩ | h⟩
            · by_cases hjj : j = j₀
              · subst hjj
                exact Or.inl ⟨j, hA' ▸ Finset.mem_erase.mpr ⟨hla, hj⟩⟩
              · exact Or.inl ⟨j, by simpa only [A', Function.update_of_ne hjj] using hj⟩
            · exact Or.inr h
          · rintro (⟨j, hj⟩ | h)
            · by_cases hjj : j = j₀
              · subst hjj
                rw [hA', Finset.mem_erase] at hj
                exact ⟨hj.1, Or.inl ⟨j, hj.2⟩⟩
              · have hj' : l ∈ A j := by simpa only [A', Function.update_of_ne hjj] using hj
                exact ⟨fun hla => hother j hjj (hla ▸ hA j hj'), Or.inl ⟨j, hj'⟩⟩
            · exact ⟨fun hla => haU (hla ▸ h), Or.inr h⟩
      refine ⟨b :: L, ⟨hba ▸ ha, hstep ▸ hL⟩, fun j => ?_, fun c hc hc2 => ?_, by
        simp only [List.length_cons, hlen]; exact hsum⟩
      · by_cases hj : j = j₀
        · subst hj
          rw [List.filter_cons_of_pos (by simpa [hba] using haS), hfil, hT]
          simp [T']
        · rw [List.filter_cons_of_neg (by simpa [hba] using hother j hj), hfil]
          simp [T', Function.update_of_ne hj]
      · rcases List.mem_cons.mp hc with rfl | hc
        · exact ⟨j₀, hT ▸ List.mem_cons_self⟩
        · obtain ⟨j, hj⟩ := hmem c hc hc2
          exact ⟨j, hsub j c hj⟩
    · have haS : ∀ j, a ∉ S j := hU a haU
      have hcard : (U.erase a).card + 1 = U.card := Finset.card_erase_add_one haU
      obtain ⟨L, hL, hfil, hmem, hlen⟩ := ih _
        (by omega : (∑ j, (T j).length) + (U.erase a).card < N) T A (U.erase a) rfl hnb hA hG
        (fun l hl => hU l (Finset.mem_of_mem_erase hl))
      have hstep : step rules Finset.univ (Finset.univ.biUnion A ∪ U) (a, false) =
          Finset.univ.biUnion A ∪ U.erase a := by
        have hn : a ∉ Finset.univ.biUnion A := by
          rw [Finset.mem_biUnion]
          rintro ⟨j, -, hj⟩
          exact haS j (hA j hj)
        simp only [step, Bool.false_eq_true, ite_false]
        rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem hn]
      refine ⟨(a, false) :: L, ⟨ha, hstep ▸ hL⟩, fun j => ?_, fun c hc hc2 => ?_, by
        simp only [List.length_cons, hlen]; omega⟩
      · rw [List.filter_cons_of_neg (by simpa using haS j), hfil]
      · rcases List.mem_cons.mp hc with rfl | hc
        · simp at hc2
        · exact hmem c hc hc2

end

end SigmaModel.HistoryJointLaw
