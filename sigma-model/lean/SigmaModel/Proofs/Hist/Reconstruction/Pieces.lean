module

public import SigmaModel.Proofs.Hist.Reconstruction.Locality
public import SigmaModel.Proofs.Hist.Reconstruction.Words

/-!
# Interleaving schedules on disjoint label sets (P2:L1835–1839)

A piece is a label set with a list of attempts which is its complete schedule and whose
failures stay inside the set. Pieces on disjoint label sets interleave by priority into one
piece; each is recovered by filtering, and their failures are independent.
-/

@[expose] public section

namespace SigmaModel.HistorySupportedReconstruction

open Compact Hist

variable {X Y B J : Type} [DecidableEq B] [Fintype J] [LinearOrder J] {n : ℕ} {block : X → B}
  {obs : Y → B} {rules : J → MoveRule X Y B block obs n}

omit [Fintype J] [LinearOrder J] in
theorem filter_merge_left {α : Type*} (le : α → α → Bool) (q : α → Bool) (l₁ l₂ : List α)
    (h : ∀ b ∈ l₂, q b = false) : (l₁.merge l₂ le).filter q = l₁.filter q := by
  induction l₁ generalizing l₂ with
  | nil =>
    rw [List.nil_merge, List.filter_eq_nil_iff.2 fun b hb => by simp [h b hb], List.filter_nil]
  | cons a l₁ ih₁ =>
    induction l₂ with
    | nil => rw [List.merge_right]
    | cons b l₂ ih₂ =>
      rw [List.cons_merge_cons]
      split
      · simp only [List.filter_cons, ih₁ (b :: l₂) h]
      · rw [List.filter_cons_of_neg (by simp [h b List.mem_cons_self])]
        exact ih₂ fun c hc => h c (List.mem_cons_of_mem _ hc)

omit [Fintype J] [LinearOrder J] in
theorem filter_merge_right {α : Type*} (le : α → α → Bool) (q : α → Bool) (l₁ l₂ : List α)
    (h : ∀ a ∈ l₁, q a = false) : (l₁.merge l₂ le).filter q = l₂.filter q := by
  induction l₁ generalizing l₂ with
  | nil => rw [List.nil_merge]
  | cons a l₁ ih₁ =>
    induction l₂ with
    | nil =>
      rw [List.merge_right, List.filter_eq_nil_iff.2 fun b hb => by simp [h b hb],
        List.filter_nil]
    | cons b l₂ ih₂ =>
      rw [List.cons_merge_cons]
      split
      · rw [List.filter_cons_of_neg (by simp [h a List.mem_cons_self])]
        exact ih₁ (b :: l₂) fun c hc => h c (List.mem_cons_of_mem _ hc)
      · simp only [List.filter_cons, ih₂]

/-- The order of two attempts by the priority of their labels. -/
noncomputable def leAtt (p : J → ℝ) (a b : Attempt rules) : Bool := leKey p (tag a) (tag b)

/-- The interleaving of the lists of attempts of a list of pieces. -/
noncomputable def merged (p : J → ℝ) (L : List (Finset J × List (Attempt rules))) :
    List (Attempt rules) :=
  L.foldr (fun P acc => P.2.merge acc (leAtt p)) []

/-- The union of the label sets of a list of pieces. -/
def support (L : List (Finset J × List (Attempt rules))) : Finset J :=
  L.foldr (fun P acc => P.1 ∪ acc) ∅

/-- A complete schedule on the label set, with all failures inside it. -/
def Good (rules : J → MoveRule X Y B block obs n) (p : J → ℝ)
    (P : Finset J × List (Attempt rules)) : Prop :=
  Sched (neighbours rules) p P.1 (P.2.map tag) ∧
    ∀ a ∈ P.2, a.2.isSome = true → neighbours rules a.1 ⊆ P.1

/-- Disjoint label sets. -/
def Apart (P Q : Finset J × List (Attempt rules)) : Prop := Disjoint P.1 Q.1

variable {p : J → ℝ}

omit [Fintype J] [LinearOrder J] in
theorem mem_support {L : List (Finset J × List (Attempt rules))} [DecidableEq J] {j : J} :
    j ∈ L.foldr (fun P acc => P.1 ∪ acc) ∅ ↔ ∃ P ∈ L, j ∈ P.1 := by
  induction L with
  | nil => simp
  | cons P L ih => simp [List.foldr_cons, ih]

omit [Fintype J] in
theorem mem_merged {L : List (Finset J × List (Attempt rules))} {a : Attempt rules} :
    a ∈ merged p L ↔ ∃ P ∈ L, a ∈ P.2 := by
  induction L with
  | nil => simp [merged]
  | cons P L ih =>
    change a ∈ P.2.merge (merged p L) (leAtt p) ↔ _
    rw [List.mem_merge, ih, List.exists_mem_cons_iff]

omit [Fintype J] in
theorem countP_merged (q : Attempt rules → Bool)
    (L : List (Finset J × List (Attempt rules))) :
    (merged p L).countP q = (L.map fun P => P.2.countP q).sum := by
  induction L with
  | nil => rfl
  | cons P L ih =>
    change (P.2.merge (merged p L) (leAtt p)).countP q = _
    rw [(List.merge_perm_append _).countP_eq, List.countP_append, ih, List.map_cons,
      List.sum_cons]

theorem Good.label {P : Finset J × List (Attempt rules)} (h : Good rules p P)
    {a : Attempt rules} (ha : a ∈ P.2) : a.1 ∈ P.1 := by
  refine sched_label_mem h.1 subset_rfl (fun b hb hb2 => ?_) (tag a) (List.mem_map_of_mem ha)
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
  exact h.2 c hc hb2

theorem self_mem_neighbours (j : J) : j ∈ neighbours rules j := by
  classical
  exact Finset.mem_insert_self _ _

theorem mem_neighbours_comm (j k : J) : j ∈ neighbours rules k ↔ k ∈ neighbours rules j := by
  classical
  unfold neighbours Compact.adjacent
  simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [eq_comm, Finset.inter_comm]

theorem disjoint_patch_of_notMem {j k : J} (h : k ∉ neighbours rules j) :
    Disjoint (rules j).patch (rules k).patch := by
  classical
  rw [Finset.disjoint_iff_inter_eq_empty]
  by_contra hne
  exact h (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩))

/-- Failures of pieces on disjoint label sets have disjoint patches. -/
theorem indep_of_apart {P Q : Finset J × List (Attempt rules)} (hP : Good rules p P)
    (hQ : Good rules p Q) (h : Apart P Q) {a b : Attempt rules} (ha : a ∈ P.2)
    (hb : b ∈ Q.2) : Indep a b := fun has _ =>
  disjoint_patch_of_notMem fun hn => Finset.disjoint_left.1 h (hP.2 a ha has hn) (hQ.label hb)

theorem good_merge {P Q : Finset J × List (Attempt rules)} (hP : Good rules p P)
    (hQ : Good rules p Q) (h : Apart P Q) :
    Good rules p (P.1 ∪ Q.1, P.2.merge Q.2 (leAtt p)) := by
  have hcl : ∀ R : Finset J × List (Attempt rules), Good rules p R → ∀ a ∈ R.2.map tag,
      a.2 = true → neighbours rules a.1 ⊆ R.1 := by
    intro R hR a ha ha2
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ha
    exact hR.2 c hc ha2
  constructor
  · have hmap : (P.2.merge Q.2 (leAtt p)).map tag =
        (P.2.map tag).merge (Q.2.map tag) (leKey p) :=
      List.map_merge fun _ _ _ _ => rfl
    rw [hmap]
    exact sched_merge h (hcl P hP) (hcl Q hQ) subset_rfl subset_rfl hP.1 hQ.1
  · intro a ha has
    rcases List.mem_merge.1 ha with ha | ha
    · exact (hP.2 a ha has).trans Finset.subset_union_left
    · exact (hQ.2 a ha has).trans Finset.subset_union_right

theorem good_merged {L : List (Finset J × List (Attempt rules))} (hL : L.Pairwise Apart)
    (hg : ∀ P ∈ L, Good rules p P) : Good rules p (support L, merged p L) := by
  induction L with
  | nil =>
    exact ⟨rfl, fun a ha => absurd ha List.not_mem_nil⟩
  | cons P L ih =>
    rw [List.pairwise_cons] at hL
    have hL' := ih hL.2 fun Q hQ => hg Q (List.mem_cons_of_mem _ hQ)
    refine good_merge (hg P List.mem_cons_self) hL' ?_
    refine Finset.disjoint_left.2 fun j hj hj' => ?_
    obtain ⟨Q, hQ, hjQ⟩ := mem_support.1 hj'
    exact Finset.disjoint_left.1 (hL.1 Q hQ) hj hjQ

/-- Each piece is recovered from the interleaving. -/
theorem filter_merged {L : List (Finset J × List (Attempt rules))} (hL : L.Pairwise Apart)
    (hg : ∀ P ∈ L, Good rules p P) :
    ∀ P ∈ L, (merged p L).filter (fun a => decide (a.1 ∈ P.1)) = P.2 := by
  induction L with
  | nil => exact fun P hP => absurd hP List.not_mem_nil
  | cons Q L ih =>
    rw [List.pairwise_cons] at hL
    have hQ := hg Q List.mem_cons_self
    have hg' : ∀ P ∈ L, Good rules p P := fun P hP => hg P (List.mem_cons_of_mem _ hP)
    intro P hP
    change (Q.2.merge (merged p L) (leAtt p)).filter _ = _
    rcases List.mem_cons.1 hP with rfl | hP
    · rw [filter_merge_left, List.filter_eq_self.2 fun a ha => decide_eq_true (hQ.label ha)]
      intro b hb
      obtain ⟨R, hR, hbR⟩ := mem_merged.1 hb
      exact decide_eq_false fun h => Finset.disjoint_left.1 (hL.1 R hR) h ((hg' R hR).label hbR)
    · rw [filter_merge_right, ih hL.2 hg' P hP]
      exact fun a ha => decide_eq_false fun h =>
        Finset.disjoint_left.1 (hL.1 P hP) (hQ.label ha) h

/-- The interleaving of supported pieces is supported. -/
theorem supportedWord_merged (hl : ∀ j, (rules j).Local)
    {L : List (Finset J × List (Attempt rules))} (hL : L.Pairwise Apart)
    (hg : ∀ P ∈ L, Good rules p P) {r : Config X n × Config Y n}
    (hs : ∀ P ∈ L, SupportedWord r P.2) : SupportedWord r (merged p L) := by
  induction L with
  | nil => intro k; exact k.elim0
  | cons Q L ih =>
    rw [List.pairwise_cons] at hL
    have hg' : ∀ P ∈ L, Good rules p P := fun P hP => hg P (List.mem_cons_of_mem _ hP)
    refine supportedWord_merge hl _ _ _ (fun a ha b hb => ?_) (hs Q List.mem_cons_self)
      (ih hL.2 hg' fun P hP => hs P (List.mem_cons_of_mem _ hP))
    obtain ⟨R, hR, hbR⟩ := mem_merged.1 hb
    exact indep_of_apart (hg Q List.mem_cons_self) (hg' R hR) (hL.1 R hR) ha hbR

end SigmaModel.HistorySupportedReconstruction
