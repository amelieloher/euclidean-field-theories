module

public import SigmaModel.Proofs.Hist.ForcedLast.Shapes
public import SigmaModel.Proofs.Hist.ForcedLast.ProductMeasure
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# The reference measure of full valid runs, for `HistoryForcedLast.Stmt`
(P2:L1839–1864, u.hist.interleave).

The components of a full valid run are distributed by the collection reference
measure: the priorities of the labels outside all components integrate out.
-/

@[expose] public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist
open scoped ENNReal

namespace SigmaModel.HistoryForcedLast

variable {X Y B J : Type} [DecidableEq B] [Fintype J] [LinearOrder J] {n : ℕ}
  {block : X → B} {obsBlock : Y → B}
  {rules : J → MoveRule X Y B block obsBlock n} {budget : ℕ}

set_option linter.unusedSectionVars false

/-- Priorities and marks of a word of a given shape. -/
abbrev Data (rules : J → MoveRule X Y B block obsBlock n) (s : Shape J budget) :=
  (s.1 → ℝ) × Marks rules s

/-- The reference measure of one shape. -/
noncomputable def shapeMeasure (rules : J → MoveRule X Y B block obsBlock n)
    (s : Shape J budget) : Measure (Data rules s) :=
  (Measure.pi fun _ : s.1 => priorityReference).prod
    (Measure.pi (markReference (rules := rules) s))

theorem wordReference_eq :
    (wordReference : Measure (Hist.Word rules (budget := budget))) =
      Measure.sum fun s => (shapeMeasure rules s).map (Sigma.mk s) := rfl

instance : IsProbabilityMeasure priorityReference := by
  constructor
  rw [priorityReference, Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num

/-- The priority function of the data of a shape. -/
def priorityOf (s : Shape J budget) (p : s.1 → ℝ) (j : J) : ℝ :=
  if h : j ∈ s.1 then p ⟨j, h⟩ else 0

/-- The shape with no label and no letter. -/
def emptyShape : Shape J budget := (∅, ⟨0, Fin.elim0⟩)

theorem shapeWord_emptyShape : shapeWord (emptyShape : Shape J budget) = [] :=
  List.ofFn_zero

/-- The collection slot of the data of a shape. -/
def slot (s : Shape J budget) (x : Data rules s) :
    Unit ⊕ Hist.Word rules (budget := budget) :=
  if s = emptyShape then Sum.inl () else Sum.inr ⟨s, x⟩

theorem slot_shape {s t : Shape J budget} {x : Data rules s} {y : Data rules t}
    (h : slot s x = slot t y) : s = t := by
  unfold slot at h
  split_ifs at h with hs ht
  · exact hs.trans ht.symm
  · exact congrArg Sigma.fst (Sum.inr.inj h)

/-- The data of the restriction to the slot of `j`. -/
noncomputable def localData (s : Shape J budget) (j : J) (x : Data rules s) :
    Data rules (shapeRestrict s (slotSet rules s j)) :=
  (fun k : (shapeRestrict s (slotSet rules s j)).1 => priorityOf s x.1 k.val,
    fun i => x.2 ((positions s (slotSet rules s j)).get i))

theorem collection_eq (g : Hist.Word rules (budget := budget)) :
    g.collection = fun j => slot (shapeRestrict g.1 (slotSet rules g.1 j))
      (localData g.1 j g.2) := by
  classical
  funext j
  have hc : g.component j = shapeComponent rules g.1 j := by
    ext k
    rw [mem_shapeComponent]
    unfold Hist.Word.component
    rw [Finset.mem_filter]
  have key : ∀ A : Finset J, A = slotSet rules g.1 j → A.Nonempty →
      (Sum.inr (g.restrict A) : Unit ⊕ Hist.Word rules (budget := budget)) =
        slot (shapeRestrict g.1 (slotSet rules g.1 j)) (localData g.1 j g.2) := by
    rintro A rfl hA
    unfold slot
    rw [ite_eq_right]
    · rfl
    intro h
    have h1 : slotSet rules g.1 j = ∅ := congrArg Prod.fst h
    exact hA.ne_empty h1
  unfold Hist.Word.collection
  split_ifs with h
  · have h' : j ∈ g.1.failures ∧ ∀ k ∈ shapeComponent rules g.1 j, j ≤ k := hc ▸ h
    refine key _ ?_ ⟨j, ?_⟩
    · rw [hc]
      exact (ite_eq_left h').symm
    · rw [hc]
      exact (mem_neighbourhood _ _).2
        ⟨j, self_mem_shapeComponent h'.1, self_mem_neighbours j⟩
  · have h' : ¬(j ∈ g.1.failures ∧ ∀ k ∈ shapeComponent rules g.1 j, j ≤ k) := hc ▸ h
    have h1 : slotSet rules g.1 j = ∅ := ite_eq_right h'
    have h2 : shapeRestrict g.1 (slotSet rules g.1 j) = emptyShape := by
      refine shape_ext h1 ?_
      rw [shapeWord_restrict, shapeWord_emptyShape, h1, List.filter_eq_nil_iff]
      simp
    unfold slot
    rw [ite_eq_left h2]

theorem measurableSet_sigma {ι : Type*} {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
    {t : Set (Σ i, β i)} (h : ∀ i, MeasurableSet (Sigma.mk i ⁻¹' t)) : MeasurableSet t := by
  change MeasurableSet[⨅ i, MeasurableSpace.map (Sigma.mk i) inferInstance] t
  rw [MeasurableSpace.measurableSet_iInf]
  exact h

theorem measurable_sigma_mk {ι : Type*} {β : ι → Type*} [∀ i, MeasurableSpace (β i)] (i : ι) :
    Measurable (Sigma.mk i : β i → Σ i, β i) := by
  refine fun t ht => ?_
  change MeasurableSet[⨅ i, MeasurableSpace.map (Sigma.mk i) inferInstance] t at ht
  rw [MeasurableSpace.measurableSet_iInf] at ht
  exact ht i

theorem measurable_slot (s : Shape J budget) :
    Measurable (slot s : Data rules s → Unit ⊕ Hist.Word rules (budget := budget)) := by
  unfold slot
  by_cases h : s = emptyShape
  · simp only [ite_eq_left h]
    exact measurable_const
  · simp only [ite_eq_right h]
    exact measurable_inr.comp (measurable_sigma_mk s)

theorem measurable_priorityOf (s : Shape J budget) (k : J) :
    Measurable fun x : Data rules s => priorityOf s x.1 k := by
  unfold priorityOf
  by_cases h : k ∈ s.1
  · simp only [dite_eq_left h]
    exact (measurable_pi_apply (⟨k, h⟩ : s.1)).comp measurable_fst
  · simp only [dite_eq_right h]
    exact measurable_const

theorem measurable_localData (s : Shape J budget) (j : J) :
    Measurable (localData (rules := rules) s j) :=
  (Measurable.of_eval fun k : (shapeRestrict s (slotSet rules s j)).1 =>
    measurable_priorityOf (rules := rules) s k.val).prodMk
    (Measurable.of_eval fun _ => (measurable_pi_apply _).comp measurable_snd)

theorem measurable_collection :
    Measurable fun g : Hist.Word rules (budget := budget) => g.collection := by
  intro t ht
  refine measurableSet_sigma fun s => ?_
  have h : Measurable fun x : Data rules s => fun j =>
      slot (shapeRestrict s (slotSet rules s j)) (localData s j x) :=
    Measurable.of_eval fun j => (measurable_slot _).comp (measurable_localData s j)
  have e : Sigma.mk s ⁻¹' ((fun g : Hist.Word rules (budget := budget) => g.collection) ⁻¹' t) =
      (fun x : Data rules s => fun j =>
        slot (shapeRestrict s (slotSet rules s j)) (localData s j x)) ⁻¹' t := by
    ext x
    simp only [Set.mem_preimage, collection_eq]
  rw [e]
  exact h ht

theorem measurableSet_run {α : Type*} [MeasurableSpace α] {N : J → Finset J} {p : α → J → ℝ}
    (hp : ∀ k, Measurable fun a => p a k) (S P : Finset J) (w : List (J × Bool)) :
    MeasurableSet {a | Run N (p a) S P w} := by
  induction w generalizing P with
  | nil => exact MeasurableSet.const (P = ∅)
  | cons b w ih =>
    have h : MeasurableSet {a | ∀ k ∈ P, Before (p a) b.1 k} := by
      have e : {a | ∀ k ∈ P, Before (p a) b.1 k} =
          ⋂ k ∈ P, ({a | p a b.1 < p a k} ∪ ({a | p a b.1 = p a k} ∩ {_a | b.1 ≤ k})) := by
        ext a
        simp [Before]
      rw [e]
      exact P.measurableSet_biInter fun k _ => (measurableSet_lt (hp _) (hp _)).union
        ((measurableSet_eq_fun (hp _) (hp _)).inter (MeasurableSet.const _))
    exact (MeasurableSet.const (b.1 ∈ P)).inter (h.inter (ih _))

theorem measurableSet_flags (s : Shape J budget) :
    MeasurableSet {x : Data rules s | ∀ i, (x.2 i).getRight?.isSome = (s.2.2 i).2} := by
  have e : {x : Data rules s | ∀ i, (x.2 i).getRight?.isSome = (s.2.2 i).2} =
      ⋂ i, (fun x : Data rules s => x.2 i) ⁻¹'
        (if (s.2.2 i).2 then Set.range Sum.inr else Set.range Sum.inl) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage]
    refine forall_congr' fun i => ?_
    cases (s.2.2 i).2 <;> cases x.2 i <;> simp
  rw [e]
  refine MeasurableSet.iInter fun i => (measurable_pi_apply i).comp measurable_snd ?_
  split
  · exact measurableSet_range_inr
  · exact measurableSet_range_inl

theorem measurableSet_valid :
    MeasurableSet {g : Hist.Word rules (budget := budget) | g.Valid} := by
  refine measurableSet_sigma fun s => ?_
  have e : Sigma.mk s ⁻¹' {g : Hist.Word rules (budget := budget) | g.Valid} =
      (⋂ j ∈ s.1, {x : Data rules s | 0 ≤ priorityOf s x.1 j ∧ priorityOf s x.1 j ≤ 1}) ∩
        ({x | ∀ i, (x.2 i).getRight?.isSome = (s.2.2 i).2} ∩
          {x | Run (neighbours rules) (priorityOf s x.1) s.1 s.1 (shapeWord s)}) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    exact valid_iff (rules := rules) ⟨s, x⟩
  rw [e]
  refine (s.1.measurableSet_biInter fun j _ => ?_).inter
    ((measurableSet_flags s).inter
      (measurableSet_run (fun k => measurable_priorityOf s k) _ _ _))
  exact (measurableSet_le measurable_const (measurable_priorityOf s j)).inter
    (measurableSet_le (measurable_priorityOf s j) measurable_const)

theorem measurableSet_fullValid :
    MeasurableSet {g : Hist.Word rules (budget := budget) | g.Valid ∧ g.1.1 = Finset.univ} := by
  refine measurableSet_valid.inter (measurableSet_sigma fun s => ?_)
  exact MeasurableSet.const (s.1 = Finset.univ)

section Probability

variable (hp : ∀ j, IsProbabilityMeasure (rules j).reference)

include hp

theorem markReference_prob (s : Shape J budget) (i : Fin s.2.1.val) :
    IsProbabilityMeasure (markReference (rules := rules) s i) := by
  have := hp (s.2.2 i).1
  unfold markReference
  split
  · exact (Measure.isProbabilityMeasure_map_iff measurable_inr.aemeasurable).2 this
  · infer_instance

theorem shapeMeasure_prob (s : Shape J budget) :
    IsProbabilityMeasure (shapeMeasure rules s) := by
  have := markReference_prob hp s
  unfold shapeMeasure
  infer_instance

/-- Almost surely the marks agree with the letters and the priorities lie in the unit
interval. -/
theorem ae_shapeMeasure (s : Shape J budget) : ∀ᵐ x ∂shapeMeasure rules s,
    (∀ i, (x.2 i).getRight?.isSome = (s.2.2 i).2) ∧
      ∀ j, 0 ≤ priorityOf s x.1 j ∧ priorityOf s x.1 j ≤ 1 := by
  have := markReference_prob hp s
  have h1 : ∀ᵐ x ∂Measure.pi (markReference (rules := rules) s),
      ∀ i, (x i).getRight?.isSome = (s.2.2 i).2 := by
    rw [ae_all_iff]
    intro i
    have h : ∀ᵐ y ∂markReference (rules := rules) s i, y.getRight?.isSome = (s.2.2 i).2 := by
      unfold markReference
      split
      · rename_i hf
        have hm : MeasurableSet {y : Unit ⊕ (rules (s.2.2 i).1).Mark |
            y.getRight?.isSome = (s.2.2 i).2} := by
          have e : {y : Unit ⊕ (rules (s.2.2 i).1).Mark |
              y.getRight?.isSome = (s.2.2 i).2} = Set.range Sum.inr := by
            ext y
            cases y <;> simp [hf]
          rw [e]
          exact measurableSet_range_inr
        rw [ae_map_iff measurable_inr.aemeasurable hm]
        exact Filter.Eventually.of_forall fun y => by simp [hf]
      · rename_i hf
        have hm : MeasurableSet {y : Unit ⊕ (rules (s.2.2 i).1).Mark |
            y.getRight?.isSome = (s.2.2 i).2} := by
          have e : {y : Unit ⊕ (rules (s.2.2 i).1).Mark |
              y.getRight?.isSome = (s.2.2 i).2} = Set.range Sum.inl := by
            ext y
            cases y <;> simp [hf]
          rw [e]
          exact measurableSet_range_inl
        rw [ae_dirac_iff hm]
        simp [hf]
    exact (measurePreserving_eval (markReference (rules := rules) s) i).quasiMeasurePreserving.ae h
  have h2 : ∀ᵐ x ∂Measure.pi (fun _ : s.1 => priorityReference),
      ∀ j : s.1, x j ∈ Set.Icc (0 : ℝ) 1 := by
    rw [ae_all_iff]
    intro j
    have h : ∀ᵐ y ∂priorityReference, y ∈ Set.Icc (0 : ℝ) 1 :=
      ae_restrict_mem measurableSet_Icc
    exact (measurePreserving_eval (fun _ : s.1 => priorityReference)
      j).quasiMeasurePreserving.ae h
  unfold shapeMeasure
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h2,
    Measure.quasiMeasurePreserving_snd.ae h1] with x hx1 hx2
  refine ⟨hx2, fun j => ?_⟩
  unfold priorityOf
  split
  · exact hx1 _
  · exact ⟨le_rfl, zero_le_one⟩

end Probability

/-! ### The collection side -/

/-- The labels outside all slots. -/
abbrev Free (c : J → Shape J budget) := {k : J // ∀ j, k ∉ (c j).1}

/-- The data of a family of slots. -/
abbrev Family (rules : J → MoveRule X Y B block obsBlock n) (c : J → Shape J budget) :=
  ∀ j, Data rules (c j)

/-- The priorities of all labels, from those of the slots and of the free labels. -/
noncomputable def assemble (c : J → Shape J budget) (y : Family rules c) (q : Free c → ℝ)
    (k : J) : ℝ :=
  if h : ∃ j, k ∈ (c j).1 then (y h.choose).1 ⟨k, h.choose_spec⟩
  else q ⟨k, not_exists.1 h⟩

/-- The collection of a family of slots. -/
def slots (c : J → Shape J budget) (y : Family rules c) : Hist.Collection rules budget :=
  fun j => slot (c j) (y j)

/-- The runs inside all slots are greedy. -/
def LocalRuns (c : J → Shape J budget) (y : Family rules c) : Prop :=
  ∀ j, Run (neighbours rules) (priorityOf (c j) (y j).1) (c j).1 (c j).1 (shapeWord (c j))

/-- The shape conditions of a family of slots. -/
def GoodSlot (rules : J → MoveRule X Y B block obsBlock n) (cap : ℕ) (j : J)
    (s : Shape J budget) : Prop :=
  s = emptyShape ∨ (connected rules s.failures ∧ s.1 = neighbourhood rules s.failures ∧
    s.count ≤ cap ∧ j ∈ s.failures ∧ ∀ k ∈ s.failures, j ≤ k)

def Good (rules : J → MoveRule X Y B block obsBlock n) (cap : ℕ)
    (c : J → Shape J budget) : Prop :=
  (∀ j, GoodSlot rules cap j (c j)) ∧ Pairwise (Function.onFun Disjoint fun j => (c j).1)

theorem measurable_slots (c : J → Shape J budget) : Measurable (slots (rules := rules) c) :=
  Measurable.of_eval fun j => (measurable_slot _).comp (measurable_pi_apply j)

theorem measurable_assemble (c : J → Shape J budget) (k : J) :
    Measurable fun z : Family rules c × (Free c → ℝ) => assemble c z.1 z.2 k := by
  unfold assemble
  by_cases h : ∃ j, k ∈ (c j).1
  · simp only [dite_eq_left h]
    exact (measurable_pi_apply (⟨k, h.choose_spec⟩ : (c h.choose).1)).comp
      (measurable_fst.comp ((measurable_pi_apply h.choose).comp measurable_fst))
  · simp only [dite_eq_right h]
    exact (measurable_pi_apply (⟨k, not_exists.1 h⟩ : Free c)).comp measurable_snd

theorem measurableSet_localRuns (c : J → Shape J budget) :
    MeasurableSet {y : Family rules c | LocalRuns c y} := by
  have e : {y : Family rules c | LocalRuns c y} = ⋂ j, (fun y : Family rules c => y j) ⁻¹'
      {x | Run (neighbours rules) (priorityOf (c j) x.1) (c j).1 (c j).1 (shapeWord (c j))} := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage]
    rfl
  rw [e]
  exact MeasurableSet.iInter fun j => measurable_pi_apply j
    (measurableSet_run (fun k => measurable_priorityOf _ k) _ _ _)

end SigmaModel.HistoryForcedLast
