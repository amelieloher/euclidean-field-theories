module

public import SigmaModel.Proofs.Hist.InverseExists.Measurable

/-!
# HistoryRetainedMatch: slots of a collection (P2:L1982–2001, L2176)

A history occupies the slot of its least failing label. Collections are read
off a list of histories, and collections whose members lie in a set of words.
-/

@[expose] public section

open MeasureTheory SigmaModel.Compact SigmaModel.HistoryInverseExists

namespace SigmaModel.HistoryRetainedMatch

open Hist

noncomputable section

variable {X Y B J : Type} [Fintype B] [DecidableEq B] [Fintype J] [LinearOrder J] {n : ℕ}
  {block : X → B} {obsBlock : Y → B} {rules : J → MoveRule X Y B block obsBlock n}
  {budget : ℕ}

/-- The label `j` is the least failing label of the word. -/
def Lead (j : J) (g : Word rules (budget := budget)) : Prop :=
  j ∈ g.1.failures ∧ ∀ k ∈ g.1.failures, j ≤ k

/-- The slot entry is a word led by `j`. -/
def LeadS (j : J) (u : Unit ⊕ Word rules (budget := budget)) : Prop :=
  ∃ g, u = Sum.inr g ∧ Lead j g

open Classical in
/-- The first entry of the list which is led by `j`. -/
def slot (j : J) (l : List (Unit ⊕ Word rules (budget := budget))) :
    Unit ⊕ Word rules (budget := budget) :=
  l.foldr (fun u acc => if LeadS j u then u else acc) (Sum.inl ())

/-- The collection of a finite family of words. -/
def toColl {k : ℕ} (w : Fin k → Word rules (budget := budget)) : Collection rules budget :=
  fun j => slot j (List.ofFn fun i => Sum.inr (w i))

/-- The label sets are pairwise disjoint. -/
def Compat {k : ℕ} (w : Fin k → Word rules (budget := budget)) : Prop :=
  ∀ i i', i ≠ i' → Disjoint (w i).1.1 (w i').1.1

/-- Compatible collections with members in `A`, each in its slot. -/
def RColl (A : Set (Word rules (budget := budget))) : Set (Collection rules budget) :=
  {γ | (∀ j g, γ j = Sum.inr g → g ∈ A ∧ Lead j g) ∧
    ∀ j k g h, j ≠ k → γ j = Sum.inr g → γ k = Sum.inr h → Disjoint g.1.1 h.1.1}

omit [Fintype B] [Fintype J] in
theorem Lead.unique {j k : J} {g : Word rules (budget := budget)} (h : Lead j g)
    (h' : Lead k g) : j = k :=
  le_antisymm (h.2 k h'.1) (h'.2 j h.1)

omit [Fintype B] in
theorem exists_lead {g : Word rules (budget := budget)} {cap : ℕ} (hg : g.IsHistory cap) :
    ∃ j, Lead j g :=
  ⟨_, g.1.failures.min'_mem (failures_nonempty hg),
    fun k hk => g.1.failures.min'_le k hk⟩

omit [Fintype B] in
theorem not_disjoint_of_lead {j : J} {g h : Word rules (budget := budget)} {cap : ℕ}
    (hg : g.IsHistory cap) (hh : h.IsHistory cap) (a : Lead j g) (b : Lead j h) :
    ¬Disjoint g.1.1 h.1.1 := fun H =>
  Finset.disjoint_left.mp H (failures_subset hg a.1) (failures_subset hh b.1)

omit [Fintype B] [Fintype J] in
theorem slot_eq_inr_iff {j : J} {l : List (Unit ⊕ Word rules (budget := budget))}
    (huniq : ∀ g h, Sum.inr g ∈ l → Sum.inr h ∈ l → Lead j g → Lead j h → g = h)
    (g : Word rules (budget := budget)) :
    slot j l = Sum.inr g ↔ Sum.inr g ∈ l ∧ Lead j g := by
  classical
  induction l with
  | nil => simp [slot]
  | cons u l ih =>
    have ih' := ih fun a b ha hb => huniq a b (List.mem_cons_of_mem _ ha)
      (List.mem_cons_of_mem _ hb)
    have hc : slot j (u :: l) = if LeadS j u then u else slot j l := rfl
    rw [hc, List.mem_cons]
    by_cases hu : LeadS j u
    · simp only [hu, ite_true]
      obtain ⟨a, rfl, ha⟩ := hu
      constructor
      · intro h
        obtain rfl := Sum.inr_injective h
        exact ⟨Or.inl rfl, ha⟩
      · rintro ⟨h | h, hg⟩
        · exact h.symm
        · exact congrArg Sum.inr
            (huniq a g List.mem_cons_self (List.mem_cons_of_mem _ h) ha hg)
    · simp only [hu, ite_false]
      rw [ih']
      constructor
      · exact fun h => ⟨Or.inr h.1, h.2⟩
      · rintro ⟨h | h, hg⟩
        · exact absurd ⟨g, h.symm, hg⟩ hu
        · exact ⟨h, hg⟩

omit [Fintype B] in
theorem toColl_eq_inr_iff {k : ℕ} {w : Fin k → Word rules (budget := budget)} {cap : ℕ}
    (hw : ∀ i, (w i).IsHistory cap) (hc : Compat w) (j : J)
    (g : Word rules (budget := budget)) :
    toColl w j = Sum.inr g ↔ (∃ i, w i = g) ∧ Lead j g := by
  have hm : ∀ a : Word rules (budget := budget),
      Sum.inr a ∈ (List.ofFn fun i => (Sum.inr (w i) : Unit ⊕ _)) ↔ ∃ i, w i = a := by
    intro a
    simp [List.mem_ofFn]
  unfold toColl
  rw [slot_eq_inr_iff, hm]
  intro a b ha hb la lb
  obtain ⟨i, rfl⟩ := (hm a).1 ha
  obtain ⟨i', rfl⟩ := (hm b).1 hb
  by_cases h : i = i'
  · rw [h]
  · exact absurd (hc i i' h) (not_disjoint_of_lead (hw i) (hw i') la lb)

omit [Fintype B] in
theorem toColl_mem {k : ℕ} {w : Fin k → Word rules (budget := budget)} {cap : ℕ}
    {A : Set (Word rules (budget := budget))} (hA : ∀ g ∈ A, g.IsHistory cap)
    (hw : ∀ i, w i ∈ A) (hc : Compat w) : toColl w ∈ RColl A := by
  have h := toColl_eq_inr_iff (fun i => hA _ (hw i)) hc
  refine ⟨fun j g hg => ?_, fun j l g g' hjl hg hg' => ?_⟩
  · obtain ⟨⟨i, rfl⟩, hl⟩ := (h j g).1 hg
    exact ⟨hw i, hl⟩
  · obtain ⟨⟨i, rfl⟩, hl⟩ := (h j g).1 hg
    obtain ⟨⟨i', rfl⟩, hl'⟩ := (h l g').1 hg'
    refine hc i i' fun e => hjl ?_
    subst e
    exact hl.unique hl'

omit [Fintype B] [Fintype J] [LinearOrder J] in
theorem measurableSet_shapes_fin [Finite J] {k : ℕ} (p : (Fin k → Shape J budget) → Prop) :
    MeasurableSet {w : Fin k → Word rules (budget := budget) | p fun i => (w i).1} := by
  have h : {w : Fin k → Word rules (budget := budget) | p fun i => (w i).1} =
      ⋃ s ∈ {s | p s}, ⋂ i, (fun w : Fin k → Word rules (budget := budget) => w i) ⁻¹'
        {g | g.1 = s i} := by
    ext w
    change p (fun i => (w i).1) ↔ _
    simp only [Set.mem_iUnion, Set.mem_iInter, exists_prop]
    constructor
    · exact fun h => ⟨fun i => (w i).1, h, fun _ => rfl⟩
    · rintro ⟨s, hs, hw⟩
      have : (fun i => (w i).1) = s := funext hw
      rw [this]
      exact hs
  rw [h]
  refine MeasurableSet.biUnion (Set.to_countable _) fun s _ => MeasurableSet.iInter fun i => ?_
  exact measurable_pi_apply (X := fun _ : Fin k => Word rules (budget := budget)) i
    (measurableSet_shape fun t => t = s i)

omit [Fintype B] [LinearOrder J] in
theorem measurableSet_compat (k : ℕ) :
    MeasurableSet {w : Fin k → Word rules (budget := budget) | Compat w} :=
  measurableSet_shapes_fin fun s => ∀ i i', i ≠ i' → Disjoint (s i).1 (s i').1

omit [Fintype B] [Fintype J] in
theorem measurableSet_leadS (j : J) :
    MeasurableSet {u : Unit ⊕ Word rules (budget := budget) | LeadS j u} := by
  refine measurableSet_sum_iff.2 ⟨?_, ?_⟩
  · have h : Sum.inl ⁻¹' {u : Unit ⊕ Word rules (budget := budget) | LeadS j u} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun x hx => ?_
      obtain ⟨g, h, -⟩ := hx
      exact Sum.inl_ne_inr h
    rw [h]
    exact MeasurableSet.empty
  · have h : Sum.inr ⁻¹' {u : Unit ⊕ Word rules (budget := budget) | LeadS j u} =
        {g : Word rules (budget := budget) |
          j ∈ g.1.failures ∧ ∀ k ∈ g.1.failures, j ≤ k} := by
      ext x
      constructor
      · rintro ⟨g, h, l⟩
        cases Sum.inr_injective h
        exact l
      · exact fun l => ⟨x, rfl, l⟩
    rw [h]
    exact measurableSet_shape fun s => j ∈ s.failures ∧ ∀ k ∈ s.failures, j ≤ k

omit [Fintype B] [Fintype J] in
theorem measurable_slot {α ι : Type*} [MeasurableSpace α] (j : J) (l : List ι)
    (u : ι → α → Unit ⊕ Word rules (budget := budget)) (hu : ∀ i, Measurable (u i)) :
    Measurable fun x => slot j (l.map fun i => u i x) := by
  classical
  induction l with
  | nil => exact measurable_const
  | cons a l ih =>
    exact Measurable.ite ((hu a) (measurableSet_leadS j)) (hu a) ih

omit [Fintype B] [Fintype J] in
theorem measurable_toColl (k : ℕ) :
    Measurable fun w : Fin k → Word rules (budget := budget) => toColl w := by
  refine Measurable.of_eval fun j => ?_
  unfold toColl
  simp only [List.ofFn_eq_map]
  exact measurable_slot j _ (fun i (w : Fin k → Word rules (budget := budget)) => Sum.inr (w i))
    fun i => measurable_inr.comp
      (measurable_pi_apply (X := fun _ : Fin k => Word rules (budget := budget)) i)

omit [Fintype B] in
theorem measurableSet_RColl {A : Set (Word rules (budget := budget))} (hA : MeasurableSet A) :
    MeasurableSet (RColl A) := by
  have hslot : ∀ j : J, Measurable fun γ : Collection rules budget => γ j := fun j =>
    measurable_pi_apply (X := fun _ : J => Unit ⊕ Word rules (budget := budget)) j
  have hshape : ∀ (j : J) (s : Shape J budget),
      MeasurableSet {γ : Collection rules budget | ∃ g, γ j = Sum.inr g ∧ g.1 = s} := by
    intro j s
    have h : {γ : Collection rules budget | ∃ g, γ j = Sum.inr g ∧ g.1 = s} =
        (fun γ : Collection rules budget => γ j) ⁻¹'
          (Sum.inr '' {g : Word rules (budget := budget) | g.1 = s}) := by
      ext γ
      exact ⟨fun ⟨g, h, e⟩ => ⟨g, e, h.symm⟩, fun ⟨g, e, h⟩ => ⟨g, h.symm, e⟩⟩
    rw [h]
    exact hslot j (measurableSet_inr_image.2 (measurableSet_shape fun t => t = s))
  have h : RColl A =
      (⋂ j, (fun γ : Collection rules budget => γ j) ⁻¹'
        {u | ∀ g, u = Sum.inr g → g ∈ A ∧ Lead j g}) ∩
      ⋂ j, ⋂ k, ⋂ (_ : j ≠ k), ⋂ s : Shape J budget, ⋂ t : Shape J budget,
        ⋂ (_ : ¬Disjoint s.1 t.1),
          ({γ : Collection rules budget | ∃ g, γ j = Sum.inr g ∧ g.1 = s} ∩
            {γ | ∃ g, γ k = Sum.inr g ∧ g.1 = t})ᶜ := by
    ext γ
    simp only [Set.mem_inter_iff, Set.mem_iInter]
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · rintro h j k hjk s t hst ⟨⟨g, hg, rfl⟩, ⟨g', hg', rfl⟩⟩
      exact hst (h j k g g' hjk hg hg')
    · intro h j k g g' hjk hg hg'
      by_contra hd
      exact h j k hjk g.1 g'.1 hd ⟨⟨g, hg, rfl⟩, ⟨g', hg', rfl⟩⟩
  rw [h]
  refine (MeasurableSet.iInter fun j => hslot j ?_).inter ?_
  · refine measurableSet_sum_iff.2 ⟨?_, ?_⟩
    · convert MeasurableSet.univ
      exact Set.eq_univ_of_forall fun x g h => absurd h Sum.inl_ne_inr
    · have hh : Sum.inr ⁻¹' {u : Unit ⊕ Word rules (budget := budget) |
            ∀ g, u = Sum.inr g → g ∈ A ∧ Lead j g} =
          A ∩ {g | j ∈ g.1.failures ∧ ∀ k ∈ g.1.failures, j ≤ k} := by
        ext x
        constructor
        · exact fun h => h x rfl
        · intro h g e
          cases Sum.inr_injective e
          exact h
      rw [hh]
      exact hA.inter (measurableSet_shape fun s => j ∈ s.failures ∧ ∀ k ∈ s.failures, j ≤ k)
  · refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun k =>
      MeasurableSet.iInter fun _ => MeasurableSet.iInter fun s => MeasurableSet.iInter fun t =>
      MeasurableSet.iInter fun _ => ?_
    exact ((hshape j s).inter (hshape k t)).compl

end
end SigmaModel.HistoryRetainedMatch
