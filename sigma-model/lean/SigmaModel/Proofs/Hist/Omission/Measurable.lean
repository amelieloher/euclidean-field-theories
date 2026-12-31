module

public import SigmaModel.Defs.Hist.Omissions
public import Mathlib.MeasureTheory.MeasurableSpace.Embedding

/-!
# Measurability of the inverse word of a collection (P2:L1883–1890)

Used by `HistorySiteOmission` and `HistoryFinalOmission` to push the omitted laws to the
fine configuration.
-/

public section

open MeasureTheory SigmaModel.Compact

namespace SigmaModel.HistorySiteOmission

/-- A map on a product with a countable disjoint union is measurable if it is measurable on
every summand. -/
theorem measurable_prod_sigma {α γ ι : Type*} {β : ι → Type*} [MeasurableSpace α]
    [MeasurableSpace γ] [Countable ι] [∀ i, MeasurableSpace (β i)] [∀ i, Nonempty (β i)]
    (f : α × Sigma β → γ) (h : ∀ i, Measurable fun p : α × β i => f (p.1, ⟨i, p.2⟩)) :
    Measurable f := by
  classical
  have hsig : ∀ s : Set (Sigma β), (∀ i, MeasurableSet (Sigma.mk i ⁻¹' s)) →
      MeasurableSet s := fun s hs => MeasurableSpace.measurableSet_iInf.mpr hs
  let ret : (i : ι) → Sigma β → β i := fun i x =>
    if e : x.1 = i then e ▸ x.2 else Classical.arbitrary (β i)
  have hself : ∀ (i : ι) (b : β i), ret i ⟨i, b⟩ = b := fun i b => by simp [ret]
  have hret : ∀ i, Measurable (ret i) := by
    intro i t ht
    refine hsig _ fun k => ?_
    by_cases hk : k = i
    · subst hk
      have : Sigma.mk k ⁻¹' (ret k ⁻¹' t) = t := by
        ext b
        simp [hself]
      rw [this]
      exact ht
    · have : Sigma.mk k ⁻¹' (ret i ⁻¹' t) =
          {_b : β k | Classical.arbitrary (β i) ∈ t} := by
        ext b
        simp [ret, hk]
      rw [this]
      exact MeasurableSet.const _
  have hfst : ∀ i : ι, MeasurableSet {x : Sigma β | x.1 = i} := fun i =>
    hsig _ fun k => MeasurableSet.const (k = i)
  intro S hS
  have hcover : f ⁻¹' S = ⋃ i, (Prod.snd ⁻¹' {x : Sigma β | x.1 = i}) ∩
      (fun p : α × Sigma β => (p.1, ret i p.2)) ⁻¹'
        ((fun q : α × β i => f (q.1, ⟨i, q.2⟩)) ⁻¹' S) := by
    ext ⟨a, i, b⟩
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro hp
      exact ⟨i, rfl, by rwa [hself]⟩
    · rintro ⟨k, rfl, hp⟩
      rwa [hself] at hp
  rw [hcover]
  exact MeasurableSet.iUnion fun i => (measurable_snd (hfst i)).inter
    ((measurable_fst.prodMk ((hret i).comp measurable_snd)) (h i hS))

variable {X Y B J : Type} [Fintype X] [Fintype Y] [DecidableEq B] [Fintype J]
  [LinearOrder J] {n : ℕ} {block : X → B} {obsBlock : Y → B}
  {rules : J → MoveRule X Y B block obsBlock n} {budget : ℕ}

private theorem measurable_foldl {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (l : List ι) (F : ι → α → β → β) (hF : ∀ i, Measurable fun p : α × β => F i p.1 p.2)
    (g : α → β) (hg : Measurable g) :
    Measurable fun a => l.foldl (fun b i => F i a b) (g a) := by
  induction l generalizing g with
  | nil => simpa using hg
  | cons i l ih => exact ih _ ((hF i).comp (measurable_id.prodMk hg))

open Hist in
omit [Fintype X] [Fintype Y] [LinearOrder J] in
private theorem measurable_word_undo (h : ∀ j, (rules j).Normalized) :
    Measurable fun p : State X Y n × Hist.Word rules (budget := budget) => p.2.undo p.1 := by
  refine measurable_prod_sigma _ fun s => ?_
  let step : Fin s.2.1.val → (State X Y n × ((s.1 → ℝ) × Marks rules s)) → State X Y n →
      State X Y n := fun i p z =>
    (attemptMap (rules := rules) ⟨(s.2.2 i).1, (p.2.2 i).getRight?⟩).symm z
  have hstep : ∀ i, Measurable fun q : (State X Y n × ((s.1 → ℝ) × Marks rules s)) ×
      State X Y n => step i q.1 q.2 := by
    intro i
    have hm : Measurable fun q : (rules (s.2.2 i).1).Mark × State X Y n =>
        ((rules (s.2.2 i).1).map q.1).symm q.2 := (h _).2.2.2.2.2.1
    have hsum : Measurable fun q : State X Y n × (Unit ⊕ (rules (s.2.2 i).1).Mark) =>
        (attemptMap (rules := rules) ⟨(s.2.2 i).1, q.2.getRight?⟩).symm q.1 := by
      have h0 : Measurable (Sum.elim (fun q : State X Y n × Unit => q.1)
          (fun q : State X Y n × (rules (s.2.2 i).1).Mark =>
            ((rules (s.2.2 i).1).map q.2).symm q.1)) :=
        measurable_fst.sumElim (hm.comp measurable_swap)
      have he : (fun q : State X Y n × (Unit ⊕ (rules (s.2.2 i).1).Mark) =>
          (attemptMap (rules := rules) ⟨(s.2.2 i).1, q.2.getRight?⟩).symm q.1) =
          Sum.elim (fun q : State X Y n × Unit => q.1)
            (fun q : State X Y n × (rules (s.2.2 i).1).Mark =>
              ((rules (s.2.2 i).1).map q.2).symm q.1) ∘
            MeasurableEquiv.prodSumDistrib (State X Y n) Unit (rules (s.2.2 i).1).Mark := by
        funext ⟨z, w⟩
        rcases w with u | mark <;> rfl
      rw [he]
      exact h0.comp (MeasurableEquiv.measurable _)
    exact hsum.comp (measurable_snd.prodMk
      ((measurable_pi_apply i).comp (measurable_snd.comp (measurable_snd.comp measurable_fst))))
  have heq : (fun p : State X Y n × ((s.1 → ℝ) × Marks rules s) =>
      Word.undo (rules := rules) (budget := budget) ⟨s, p.2⟩ p.1) =
      fun p => (List.finRange s.2.1.val).reverse.foldl (fun z i => step i p z) p.1 := by
    funext p
    unfold Word.undo Word.attempts
    rw [List.ofFn_eq_map, ← List.map_reverse, List.foldl_map]
    rfl
  change Measurable fun p : State X Y n × ((s.1 → ℝ) × Marks rules s) =>
    Word.undo (rules := rules) (budget := budget) ⟨s, p.2⟩ p.1
  rw [heq]
  exact measurable_foldl _ step hstep _ measurable_fst

private theorem measurable_sigmaMk' {ι : Type*} {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
    (i : ι) : Measurable (Sigma.mk i : β i → Sigma β) :=
  fun _ ht => MeasurableSpace.measurableSet_iInf.mp ht i

open Hist in
omit [Fintype X] [Fintype Y] in
private theorem measurable_word_finish (h : ∀ j, (rules j).Normalized) :
    Measurable fun p : State X Y n × Hist.Word rules (budget := budget) => p.2.finish p.1 := by
  classical
  refine measurable_prod_sigma _ fun s => Measurable.prodMk ?_ ?_
  · let step : Fin s.2.1.val → (State X Y n × ((s.1 → ℝ) × Marks rules s)) → State X Y n →
        State X Y n := fun i p z =>
      attemptMap (rules := rules) ⟨(s.2.2 i).1, (p.2.2 i).getRight?⟩ z
    have hstep : ∀ i, Measurable fun q : (State X Y n × ((s.1 → ℝ) × Marks rules s)) ×
        State X Y n => step i q.1 q.2 := by
      intro i
      have hm : Measurable fun q : (rules (s.2.2 i).1).Mark × State X Y n =>
          (rules (s.2.2 i).1).map q.1 q.2 := (h _).2.2.2.2.1
      have hsum : Measurable fun q : State X Y n × (Unit ⊕ (rules (s.2.2 i).1).Mark) =>
          attemptMap (rules := rules) ⟨(s.2.2 i).1, q.2.getRight?⟩ q.1 := by
        have h0 : Measurable (Sum.elim (fun q : State X Y n × Unit => q.1)
            (fun q : State X Y n × (rules (s.2.2 i).1).Mark =>
              (rules (s.2.2 i).1).map q.2 q.1)) :=
          measurable_fst.sumElim (hm.comp measurable_swap)
        have he : (fun q : State X Y n × (Unit ⊕ (rules (s.2.2 i).1).Mark) =>
            attemptMap (rules := rules) ⟨(s.2.2 i).1, q.2.getRight?⟩ q.1) =
            Sum.elim (fun q : State X Y n × Unit => q.1)
              (fun q : State X Y n × (rules (s.2.2 i).1).Mark =>
                (rules (s.2.2 i).1).map q.2 q.1) ∘
              MeasurableEquiv.prodSumDistrib (State X Y n) Unit (rules (s.2.2 i).1).Mark := by
          funext ⟨z, w⟩
          rcases w with u | mark <;> rfl
        rw [he]
        exact h0.comp (MeasurableEquiv.measurable _)
      exact hsum.comp (measurable_snd.prodMk
        ((measurable_pi_apply i).comp (measurable_snd.comp (measurable_snd.comp measurable_fst))))
    have heq : (fun p : State X Y n × ((s.1 → ℝ) × Marks rules s) =>
        runState p.1 (Word.attempts (rules := rules) (budget := budget) ⟨s, p.2⟩)) =
        fun p => (List.finRange s.2.1.val).foldl (fun z i => step i p z) p.1 := by
      funext p
      unfold runState Word.attempts
      rw [List.ofFn_eq_map, List.foldl_map]
      rfl
    change Measurable fun p : State X Y n × ((s.1 → ℝ) × Marks rules s) =>
      runState p.1 (Word.attempts (rules := rules) (budget := budget) ⟨s, p.2⟩)
    rw [heq]
    exact measurable_foldl _ step hstep _ measurable_fst
  · refine measurable_pi_iff.mpr fun j => ?_
    let A : Finset J := s.failures.filter fun k => Relation.ReflTransGen
      (fun a b => a ∈ s.failures ∧ b ∈ s.failures ∧ squareAdjacent rules a b) j k
    by_cases hc : j ∈ s.failures ∧ ∀ k ∈ A, j ≤ k
    swap
    · have he : (fun p : State X Y n × ((s.1 → ℝ) × Marks rules s) =>
          Word.collection (rules := rules) (budget := budget) ⟨s, p.2⟩ j) =
          fun _ => Sum.inl () := by
        funext p
        unfold Word.collection
        exact ite_eq_right hc
      change Measurable fun p : State X Y n × ((s.1 → ℝ) × Marks rules s) =>
        Word.collection (rules := rules) (budget := budget) ⟨s, p.2⟩ j
      rw [he]
      exact measurable_const
    let N := neighbourhood rules A
    let positions := (List.finRange s.2.1.val).filter fun i => (s.2.2 i).1 ∈ N
    have hlen : positions.length < budget + 1 := by
      have hp := List.length_filter_le (fun i : Fin s.2.1.val => decide ((s.2.2 i).1 ∈ N))
        (List.finRange s.2.1.val)
      rw [List.length_finRange] at hp
      exact lt_of_le_of_lt hp s.2.1.isLt
    let s' : Shape J budget := (N, ⟨⟨positions.length, hlen⟩, fun i => s.2.2 (positions.get i)⟩)
    let data : (State X Y n × ((s.1 → ℝ) × Marks rules s)) → (s'.1 → ℝ) × Marks rules s' :=
      fun p => (fun k => if hk : k.1 ∈ s.1 then p.2.1 ⟨k.1, hk⟩ else 0,
        fun i => p.2.2 (positions.get i))
    have hdata : Measurable data := by
      refine Measurable.prodMk (measurable_pi_iff.mpr fun k => ?_)
        (measurable_pi_iff.mpr fun i => ?_)
      · by_cases hk : k.1 ∈ s.1
        · simp only [dite_eq_left hk]
          exact (measurable_pi_apply _).comp (measurable_fst.comp measurable_snd)
        · simp only [dite_eq_right hk]
          exact measurable_const
      · exact (measurable_pi_apply _).comp (measurable_snd.comp measurable_snd)
    have he : (fun p : State X Y n × ((s.1 → ℝ) × Marks rules s) =>
        Word.collection (rules := rules) (budget := budget) ⟨s, p.2⟩ j) =
        fun p => Sum.inr ⟨s', data p⟩ := by
      funext p
      unfold Word.collection
      refine (ite_eq_left hc).trans ?_
      rfl
    change Measurable fun p : State X Y n × ((s.1 → ℝ) × Marks rules s) =>
      Word.collection (rules := rules) (budget := budget) ⟨s, p.2⟩ j
    rw [he]
    exact measurable_inr.comp ((measurable_sigmaMk' s').comp hdata)

omit [Fintype X] [Fintype Y] in
/-- The output and the retained collection depend measurably on the input and the run
(P2:L1823–1839). -/
theorem measurable_finish (h : ∀ j, (rules j).Normalized) :
    Measurable fun z : Hist.State X Y n × Hist.Word rules (budget := budget) =>
      z.2.finish z.1 :=
  measurable_word_finish h

omit [Fintype X] [Fintype Y] in
/-- The inverse word of a retained collection depends measurably on the output and on the
collection (P2:L1883–1890). -/
theorem measurable_collection_undo (h : ∀ j, (rules j).Normalized) :
    Measurable fun z : Hist.State X Y n × Hist.Collection rules budget =>
      Hist.Collection.undo z.2 z.1 := by
  classical
  let step : J → (Hist.State X Y n × Hist.Collection rules budget) → Hist.State X Y n →
      Hist.State X Y n := fun j p z =>
    Sum.elim (fun _ => z) (fun g => g.undo z) (p.2 j)
  have hstep : ∀ j, Measurable fun q : (Hist.State X Y n × Hist.Collection rules budget) ×
      Hist.State X Y n => step j q.1 q.2 := by
    intro j
    have h0 : Measurable (Sum.elim (fun q : Hist.State X Y n × Unit => q.1)
        (fun q : Hist.State X Y n × Hist.Word rules (budget := budget) => q.2.undo q.1)) :=
      measurable_fst.sumElim (measurable_word_undo h)
    have h1 : Measurable fun q : Hist.State X Y n × (Unit ⊕ Hist.Word rules (budget := budget)) =>
        Sum.elim (fun _ => q.1) (fun g => g.undo q.1) q.2 := by
      have he : (fun q : Hist.State X Y n × (Unit ⊕ Hist.Word rules (budget := budget)) =>
          Sum.elim (fun _ => q.1) (fun g => g.undo q.1) q.2) =
          Sum.elim (fun q : Hist.State X Y n × Unit => q.1)
            (fun q : Hist.State X Y n × Hist.Word rules (budget := budget) => q.2.undo q.1) ∘
            MeasurableEquiv.prodSumDistrib (Hist.State X Y n) Unit
              (Hist.Word rules (budget := budget)) := by
        funext ⟨z, w⟩
        rcases w with u | g <;> rfl
      rw [he]
      exact h0.comp (MeasurableEquiv.measurable _)
    exact h1.comp (measurable_snd.prodMk
      ((measurable_pi_apply j).comp (measurable_snd.comp measurable_fst)))
  have heq : ∀ z : Hist.State X Y n × Hist.Collection rules budget,
      Hist.Collection.undo z.2 z.1 =
        (Hist.members z.2).sort.foldl (fun w j => step j z w) z.1 := by
    intro z
    unfold Hist.Collection.undo Hist.memberList
    rw [List.foldl_filterMap]
    congr 1
    funext w j
    simp only [step]
    rcases z.2 j with u | g <;> rfl
  have hA : ∀ A : Finset J, Measurable fun z : Hist.State X Y n × Hist.Collection rules budget =>
      A.sort.foldl (fun w j => step j z w) z.1 := fun A =>
    measurable_foldl _ step hstep _ measurable_fst
  have hmem : ∀ A : Finset J, MeasurableSet
      {z : Hist.State X Y n × Hist.Collection rules budget | Hist.members z.2 = A} := by
    intro A
    have hr : ∀ j : J, MeasurableSet
        {z : Hist.State X Y n × Hist.Collection rules budget | (z.2 j).isRight = true} := by
      intro j
      have hs : MeasurableSet
          {w : Unit ⊕ Hist.Word rules (budget := budget) | w.isRight = true} := by
        have : {w : Unit ⊕ Hist.Word rules (budget := budget) | w.isRight = true} =
            Set.range Sum.inr := by
          ext (u | g) <;> simp
        rw [this]
        exact measurableSet_range_inr
      have hp : Measurable fun z : Hist.State X Y n × Hist.Collection rules budget => z.2 j :=
        (measurable_pi_apply j).comp measurable_snd
      exact hp hs
    have : {z : Hist.State X Y n × Hist.Collection rules budget | Hist.members z.2 = A} =
        ⋂ j : J, {z | (z.2 j).isRight = true ↔ j ∈ A} := by
      ext z
      simp [Hist.members, Finset.ext_iff]
    rw [this]
    refine MeasurableSet.iInter fun j => ?_
    by_cases hj : j ∈ A
    · simpa [hj] using hr j
    · simp only [hj, iff_false]
      exact (hr j).compl
  intro S hS
  have hcover : (fun z : Hist.State X Y n × Hist.Collection rules budget =>
      Hist.Collection.undo z.2 z.1) ⁻¹' S =
      ⋃ A : Finset J, {z | Hist.members z.2 = A} ∩
        (fun z => A.sort.foldl (fun w j => step j z w) z.1) ⁻¹' S := by
    ext z
    simp [heq z]
  rw [hcover]
  exact MeasurableSet.iUnion fun A => (hmem A).inter (hA A hS)

end SigmaModel.HistorySiteOmission
