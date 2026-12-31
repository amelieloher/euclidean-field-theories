module

public import SigmaModel.Defs.Hist.Deletion
public import SigmaModel.Proofs.Hist.BirthRates.SigmaMeasurable

/-!
# Measurability of history words and birth rates (for `HistoryBirthRates`, P2:L1982–1987)

A word is a point of a finite disjoint union over its shapes, so measurability is checked
shape by shape.
-/

public section

open MeasureTheory

namespace SigmaModel.HistoryBirthRates

open Hist Compact

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R] {d : StepData X Y (Site R R) J n}

private theorem measurable_mark_factor {α β M : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace M] (F : β → ℝ) (G : M → β → ℝ) (hF : Measurable F)
    (hG : Measurable fun z : M × β => G z.1 z.2) {x : α → β} (hx : Measurable x)
    {w : α → Unit ⊕ M} (hw : Measurable w) :
    Measurable fun a => Sum.elim (fun _ => F (x a)) (fun m => G m (x a)) (w a) :=
  (measurable_prod_sum (f := fun z (_ : Unit) => F z) (g := fun z m => G m z)
    (hF.comp measurable_fst) (hG.comp measurable_swap)).comp (hx.prodMk hw)

/-! ### Words -/

/-- The word with shape `s` and the given priorities and marks. -/
private abbrev word (s : Shape J d.budget) (p : (s.1 → ℝ) × Marks d.rules s) : d.Word :=
  ⟨s, p⟩

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
private theorem measurable_of_word {δ : Type*} [MeasurableSpace δ] {f : d.Word → δ}
    (h : ∀ s, Measurable fun p => f (word s p)) : Measurable f := fun _ ht =>
  measurableSet_of_sigma fun s => h s ht

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
theorem measurableSet_shape (Q : Shape J d.budget → Prop) :
    MeasurableSet {g : d.Word | Q g.1} :=
  measurableSet_of_sigma fun s => MeasurableSet.const (Q s)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
private theorem measurableSet_valid (s : Shape J d.budget) :
    MeasurableSet {p : (s.1 → ℝ) × Marks d.rules s | (word s p).Valid} := by
  classical
  let pr : J → (s.1 → ℝ) → ℝ := fun j π => if h : j ∈ s.1 then π ⟨j, h⟩ else 0
  have hpr : ∀ j, Measurable (pr j) := by
    intro j
    by_cases h : j ∈ s.1
    · simp only [pr, dite_eq_left h]
      exact measurable_pi_apply _
    · simp only [pr, dite_eq_right h]
      exact measurable_const
  let lab : Fin s.2.1.val → J := fun i => (s.2.2 i).1
  let pend : (Fin s.2.1.val → Bool) → ℕ → Finset J := fun b k =>
    ((List.ofFn fun i => (lab i, b i)).take k).foldl
      (fun A a => if a.2 then A ∪ (neighbours d.rules a.1 ∩ s.1) else A.erase a.1) s.1
  let pat : (s.1 → ℝ) × Marks d.rules s → Fin s.2.1.val → Bool := fun p i => (p.2 i).isRight
  have hpend : ∀ (p : (s.1 → ℝ) × Marks d.rules s) (k : ℕ),
      (word s p).pending k = pend (pat p) k := by
    intro p k
    have h1 : (List.ofFn fun i => (lab i, pat p i)) =
        (word s p).attempts.map fun a => (a.1, a.2.isSome) := by
      unfold Word.attempts
      rw [List.map_ofFn]
      refine congrArg List.ofFn (funext fun i => Prod.ext rfl ?_)
      change (p.2 i).isRight = (p.2 i).getRight?.isSome
      cases p.2 i <;> rfl
    simp only [pend, h1]
    rw [← List.map_take, List.foldl_map]
    unfold Word.pending
    congr 1
    funext A a
    obtain ⟨j, o⟩ := a
    cases o <;> rfl
  let Q : (Fin s.2.1.val → Bool) → Set (s.1 → ℝ) := fun b =>
    {π | (∀ j ∈ s.1, 0 ≤ pr j π ∧ pr j π ≤ 1) ∧
      (∀ i, lab i ∈ pend b i.val ∧ b i = (s.2.2 i).2 ∧ ∀ k ∈ pend b i.val,
        pr (lab i) π < pr k π ∨ (pr (lab i) π = pr k π ∧ lab i ≤ k)) ∧
      pend b s.2.1.val = ∅}
  have hQ : ∀ b, MeasurableSet (Q b) := by
    intro b
    refine Measurable.setOf (Measurable.and ?_ (Measurable.and ?_ measurable_const))
    · refine Measurable.forall fun j => Measurable.forall fun _ => ?_
      exact (measurableSet_le measurable_const (hpr j)).mem.and
        (measurableSet_le (hpr j) measurable_const).mem
    · refine Measurable.forall fun i => Measurable.and measurable_const
        (Measurable.and measurable_const ?_)
      refine Measurable.forall fun k => Measurable.forall fun _ => ?_
      exact (measurableSet_lt (hpr _) (hpr _)).mem.or
        ((measurableSet_eq_fun (hpr _) (hpr _)).mem.and measurable_const)
  have hpat : ∀ b, MeasurableSet {p | pat p = b} := by
    intro b
    have h1 : ∀ i, Measurable fun p => pat p i := by
      intro i
      have h2 : Measurable fun w : Unit ⊕ (d.rules (s.2.2 i).1).Mark => w.isRight := by
        have : (fun w : Unit ⊕ (d.rules (s.2.2 i).1).Mark => w.isRight) =
            Sum.elim (fun _ => false) fun _ => true := by
          funext w
          cases w <;> rfl
        rw [this]
        exact measurable_const.sumElim measurable_const
      exact h2.comp ((measurable_pi_apply i).comp measurable_snd)
    exact (Measurable.of_eval h1 : Measurable pat) (measurableSet_singleton b)
  have he : {p : (s.1 → ℝ) × Marks d.rules s | (word s p).Valid} =
      ⋃ b, {p | pat p = b} ∩ Prod.fst ⁻¹' Q b := by
    ext p
    have h1 : (word s p).Valid ↔ p.1 ∈ Q (pat p) := by
      unfold Word.Valid
      refine and_congr Iff.rfl (and_congr (forall_congr' fun i => ?_) (by rw [hpend]))
      have h2 : ((word s p).attempt i).2.isSome = pat p i := by
        change (p.2 i).getRight?.isSome = (p.2 i).isRight
        cases p.2 i <;> rfl
      dsimp only
      rw [hpend, h2]
      exact Iff.rfl
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, h1]
    exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨b, hb, h⟩ => hb ▸ h⟩
  rw [he]
  exact MeasurableSet.iUnion fun b => (hpat b).inter (measurable_fst (hQ b))

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem measurableSet_isHistory : MeasurableSet {g : d.Word | g.IsHistory d.cap} := by
  refine measurableSet_of_sigma fun s => ?_
  exact (measurableSet_valid s).inter (MeasurableSet.const
    (connected d.rules s.failures ∧ s.1 = Hist.neighbourhood d.rules s.failures ∧
      s.count ≤ d.cap))

/-! ### Inverse maps -/

variable (hN : ∀ j, (d.rules j).Normalized)
include hN

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
private theorem measurable_step (j : J) :
    Measurable fun q : (Unit ⊕ (d.rules j).Mark) × State X Y n =>
      (attemptMap (rules := d.rules) ⟨j, q.1.getRight?⟩).symm q.2 := by
  have hm : Measurable fun q : (d.rules j).Mark × State X Y n =>
      ((d.rules j).map q.1).symm q.2 := (hN j).2.2.2.2.2.1
  have h := measurable_prod_sum (α := State X Y n) (β := Unit) (γ := (d.rules j).Mark)
    (f := fun z _ => z) (g := fun z mark => ((d.rules j).map mark).symm z)
    measurable_fst (hm.comp measurable_swap)
  convert h.comp measurable_swap using 1
  funext ⟨w, z⟩
  cases w <;> rfl

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
private theorem measurable_preTest (s : Shape J d.budget) (r : State X Y n) (k : ℕ) :
    Measurable fun p : (s.1 → ℝ) × Marks d.rules s => d.preTest ⟨s, p⟩ r k := by
  let step : Fin s.2.1.val → ((s.1 → ℝ) × Marks d.rules s) → State X Y n → State X Y n :=
    fun i p z => (attemptMap (rules := d.rules) ⟨(s.2.2 i).1, (p.2 i).getRight?⟩).symm z
  have hstep : ∀ i, Measurable fun q : ((s.1 → ℝ) × Marks d.rules s) × State X Y n =>
      step i q.1 q.2 := fun i =>
    (measurable_step hN (s.2.2 i).1).comp
      (f := fun q : ((s.1 → ℝ) × Marks d.rules s) × State X Y n => (q.1.2 i, q.2))
      (((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)).prodMk
        measurable_snd)
  have he : (fun p : (s.1 → ℝ) × Marks d.rules s => d.preTest ⟨s, p⟩ r k) =
      fun p => (((List.finRange s.2.1.val).drop k).reverse).foldl (fun z i => step i p z) r := by
    funext p
    unfold StepData.preTest Word.attempts
    rw [List.ofFn_eq_map, ← List.map_drop, ← List.map_reverse, List.foldl_map]
    rfl
  rw [he]
  exact measurable_list_foldl _ step hstep _ measurable_const

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [LinearOrder J] [NeZero R] in
theorem measurable_word_undo :
    Measurable fun q : State X Y n × d.Word => q.2.undo q.1 := by
  refine measurable_prod_sigma fun s => ?_
  let step : Fin s.2.1.val → (State X Y n × ((s.1 → ℝ) × Marks d.rules s)) → State X Y n →
      State X Y n := fun i p z =>
    (attemptMap (rules := d.rules) ⟨(s.2.2 i).1, (p.2.2 i).getRight?⟩).symm z
  have hstep : ∀ i, Measurable fun q : (State X Y n × ((s.1 → ℝ) × Marks d.rules s)) ×
      State X Y n => step i q.1 q.2 := fun i =>
    (measurable_step hN (s.2.2 i).1).comp
      (f := fun q : (State X Y n × ((s.1 → ℝ) × Marks d.rules s)) × State X Y n =>
        (q.1.2.2 i, q.2))
      (((measurable_pi_apply i).comp
        (measurable_snd.comp (measurable_snd.comp measurable_fst))).prodMk measurable_snd)
  have he : (fun p : State X Y n × ((s.1 → ℝ) × Marks d.rules s) => (word s p.2).undo p.1) =
      fun p => (List.finRange s.2.1.val).reverse.foldl (fun z i => step i p z) p.1 := by
    funext p
    unfold Word.undo Word.attempts
    rw [List.ofFn_eq_map, ← List.map_reverse, List.foldl_map]
    rfl
  change Measurable fun p : State X Y n × ((s.1 → ℝ) × Marks d.rules s) => (word s p.2).undo p.1
  rw [he]
  exact measurable_list_foldl _ step hstep _ measurable_fst

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem measurable_collection_undo (r : State X Y n) :
    Measurable fun γ : d.Collection => Collection.undo γ r := by
  classical
  let step : J → d.Collection → State X Y n → State X Y n := fun j γ z =>
    Sum.elim (fun _ => z) (fun g => g.undo z) (γ j)
  have h1 : Measurable fun q : State X Y n × (Unit ⊕ d.Word) =>
      Sum.elim (fun _ => q.1) (fun g => g.undo q.1) q.2 :=
    measurable_prod_sum (f := fun z (_ : Unit) => z) (g := fun z (g : d.Word) => g.undo z)
      measurable_fst (measurable_word_undo hN)
  have hstep : ∀ j, Measurable fun q : d.Collection × State X Y n => step j q.1 q.2 := fun j =>
    h1.comp (measurable_snd.prodMk ((measurable_pi_apply j).comp measurable_fst))
  have he : ∀ γ : d.Collection,
      Collection.undo γ r = (members γ).sort.foldl (fun w j => step j γ w) r := by
    intro γ
    unfold Collection.undo memberList
    rw [List.foldl_filterMap]
    congr 1
    funext w j
    simp only [step]
    rcases γ j with u | g <;> rfl
  have hA : ∀ A : Finset J,
      Measurable fun γ : d.Collection => A.sort.foldl (fun w j => step j γ w) r := fun A =>
    measurable_list_foldl _ step hstep _ measurable_const
  have hmem : ∀ A : Finset J, MeasurableSet {γ : d.Collection | members γ = A} := by
    intro A
    have hr : ∀ j : J, MeasurableSet {γ : d.Collection | (γ j).isRight = true} := by
      intro j
      have hs : MeasurableSet {w : Unit ⊕ d.Word | w.isRight = true} := by
        have : {w : Unit ⊕ d.Word | w.isRight = true} = Set.range Sum.inr := by
          ext (u | g) <;> simp
        rw [this]
        exact measurableSet_range_inr
      exact (measurable_pi_apply j : Measurable fun γ : d.Collection => γ j) hs
    have : {γ : d.Collection | members γ = A} =
        {γ | ∀ j, (γ j).isRight = true ↔ j ∈ A} := by
      ext γ
      simp [members, Finset.ext_iff]
    rw [this]
    refine Measurable.setOf (Measurable.forall fun j => ?_)
    by_cases hj : j ∈ A
    · simpa [hj] using (hr j).mem
    · simp only [hj, iff_false]
      exact (hr j).mem.not
  intro S hS
  have hcover : (fun γ : d.Collection => Collection.undo γ r) ⁻¹' S =
      ⋃ A : Finset J, {γ | members γ = A} ∩
        (fun γ => A.sort.foldl (fun w j => step j γ w) r) ⁻¹' S := by
    ext γ
    simp [he γ]
  rw [hcover]
  exact MeasurableSet.iUnion fun A => (hmem A).inter (hA A hS)

omit hN in
omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [NeZero R] in
/-- The local weight as a product of functions of one mark and the state before the attempt. -/
private theorem localWeight_eq (g : d.Word) (r : State X Y n) [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] : d.localWeight g r =
    (∏ i : Fin g.1.2.1.val, Sum.elim (fun _ => 1)
      (fun mark => d.invJac (g.1.2.2 i).1 mark (d.preTest g r (i.val + 1))) (g.2.2 i)) *
    (∏ i : Fin g.1.2.1.val, if ∀ j, i < j → (g.1.2.2 j).1 ≠ (g.1.2.2 i).1 then 1
      else Sum.elim (fun _ => (d.rules (g.1.2.2 i).1).pass (d.preTest g r i.val))
        (fun mark => (d.rules (g.1.2.2 i).1).fail (d.preTest g r i.val, mark)) (g.2.2 i)) *
    ∏ z ∈ Finset.univ.filter (fun z =>
        (d.cutoffPatch z ∩ g.1.failures.biUnion fun j => (d.rules j).moving).Nonempty),
      d.cutoff z (d.preTest g r 0) := by
  classical
  have hundo : g.undo r = d.preTest g r 0 := by
    unfold StepData.preTest Word.undo
    rw [List.drop_zero]
  have hZ : d.cutoffsFor g = Finset.univ.filter (fun z =>
      (d.cutoffPatch z ∩ g.1.failures.biUnion fun j => (d.rules j).moving).Nonempty) := by
    unfold StepData.cutoffsFor Word.moving
    exact Finset.filter_congr fun _ _ => Iff.rfl
  unfold StepData.localWeight
  rw [hundo, hZ]
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) rfl
  · unfold StepData.jacobian
    refine Finset.prod_congr rfl fun i _ => ?_
    have ha : (g.attempt i).2 = (g.2.2 i).getRight? := rfl
    rcases h : g.2.2 i with u | mark <;> rw [h] at ha <;> split <;> rename_i h' <;>
      rw [ha] at h' <;> cases h' <;> rfl
  · refine Finset.prod_congr rfl fun i _ => ?_
    refine if_congr Iff.rfl rfl ?_
    have ha : (g.attempt i).2 = (g.2.2 i).getRight? := rfl
    unfold StepData.attemptDensity
    rcases h : g.2.2 i with u | mark <;> rw [h] at ha <;> split <;> rename_i h' <;>
      rw [ha] at h' <;> cases h' <;> rfl

omit [DecidableEq X] [DecidableEq Y] [Fintype J] [NeZero R] in
/-- The local weight at a fixed state is measurable in the word. -/
theorem measurable_localWeight (hjac : ∀ j, Measurable fun z : (d.rules j).Mark × State X Y n =>
      d.invJac j z.1 z.2) (hcut : ∀ z, Measurable (d.cutoff z)) (r : State X Y n) :
    Measurable fun g : d.Word => d.localWeight g r := by
  classical
  refine measurable_of_word fun s => ?_
  have hpre := measurable_preTest hN s r
  have hmark : ∀ i : Fin s.2.1.val,
      Measurable fun p : (s.1 → ℝ) × Marks d.rules s => p.2 i := fun i =>
    (measurable_pi_apply i).comp measurable_snd
  have h1 : ∀ i : Fin s.2.1.val, Measurable fun p : (s.1 → ℝ) × Marks d.rules s =>
      Sum.elim (fun _ => (1 : ℝ))
        (fun mark => d.invJac (s.2.2 i).1 mark (d.preTest (word s p) r (i.val + 1)))
        (p.2 i) := fun i =>
    measurable_mark_factor (fun _ => (1 : ℝ)) (fun mark z => d.invJac (s.2.2 i).1 mark z)
      measurable_const (hjac _) (hpre (i.val + 1)) (hmark i)
  have h2 : ∀ i : Fin s.2.1.val, Measurable fun p : (s.1 → ℝ) × Marks d.rules s =>
      Sum.elim (fun _ => (d.rules (s.2.2 i).1).pass (d.preTest (word s p) r i.val))
        (fun mark => (d.rules (s.2.2 i).1).fail (d.preTest (word s p) r i.val, mark))
        (p.2 i) := by
    intro i
    obtain ⟨-, -, hpass, hfail, -⟩ := hN (s.2.2 i).1
    exact measurable_mark_factor (d.rules (s.2.2 i).1).pass
      (fun mark z => (d.rules (s.2.2 i).1).fail (z, mark)) hpass (hfail.comp measurable_swap)
      (hpre i.val) (hmark i)
  have he : ∀ p : (s.1 → ℝ) × Marks d.rules s, d.localWeight (word s p) r =
      (∏ i : Fin s.2.1.val, Sum.elim (fun _ => (1 : ℝ))
        (fun mark => d.invJac (s.2.2 i).1 mark (d.preTest (word s p) r (i.val + 1))) (p.2 i)) *
      (∏ i : Fin s.2.1.val, if ∀ j, i < j → (s.2.2 j).1 ≠ (s.2.2 i).1 then 1
        else Sum.elim (fun _ => (d.rules (s.2.2 i).1).pass (d.preTest (word s p) r i.val))
          (fun mark => (d.rules (s.2.2 i).1).fail (d.preTest (word s p) r i.val, mark))
          (p.2 i)) *
      ∏ z ∈ Finset.univ.filter (fun z =>
          (d.cutoffPatch z ∩ s.failures.biUnion fun j => (d.rules j).moving).Nonempty),
        d.cutoff z (d.preTest (word s p) r 0) := fun p => localWeight_eq (word s p) r
  rw [funext he]
  refine ((Finset.measurable_prod _ fun i _ => h1 i).mul
    (Finset.measurable_prod _ fun i _ => ?_)).mul
    (Finset.measurable_prod _ fun z _ => (hcut z).comp (hpre 0))
  exact Measurable.ite (MeasurableSet.const _) measurable_const (h2 i)

omit hN

/-! ### Collections and rates -/

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem measurable_insert :
    Measurable fun z : d.Collection × d.Word => Collection.insert z.1 z.2 := by
  classical
  refine measurable_prod_sigma fun s => ?_
  by_cases h : s.failures.Nonempty
  · have he : (fun p : d.Collection × ((s.1 → ℝ) × Marks d.rules s) =>
        Collection.insert p.1 (⟨s, p.2⟩ : d.Word)) =
        fun p => Function.update p.1 (s.failures.min' h) (Sum.inr ⟨s, p.2⟩) := by
      funext p
      exact dite_eq_left h
    change Measurable fun p : d.Collection × ((s.1 → ℝ) × Marks d.rules s) =>
        Collection.insert p.1 (⟨s, p.2⟩ : d.Word)
    rw [he]
    exact measurable_update'.comp (measurable_fst.prodMk
      (measurable_inr.comp ((measurable_sigma_mk s).comp measurable_snd)))
  · have he : (fun p : d.Collection × ((s.1 → ℝ) × Marks d.rules s) =>
        Collection.insert p.1 (⟨s, p.2⟩ : d.Word)) = Prod.fst := by
      funext p
      exact dite_eq_right h
    change Measurable fun p : d.Collection × ((s.1 → ℝ) × Marks d.rules s) =>
        Collection.insert p.1 (⟨s, p.2⟩ : d.Word)
    rw [he]
    exact measurable_fst

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
private theorem measurableSet_slot (j : J) {P : d.Word → Prop}
    (hP : MeasurableSet {g | P g}) :
    MeasurableSet {γ : d.Collection | ∀ g, γ j = Sum.inr g → P g} := by
  have : {γ : d.Collection | ∀ g, γ j = Sum.inr g → P g} =
      ((fun γ : d.Collection => γ j) ⁻¹' (Sum.inr '' {g | P g}ᶜ))ᶜ := by
    ext γ
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_preimage, Set.mem_image]
    constructor
    · rintro h ⟨g, hg, he⟩
      exact hg (h g he.symm)
    · intro h g hg
      by_contra hc
      exact h ⟨g, hc, hg.symm⟩
  rw [this]
  exact ((measurable_pi_apply j : Measurable fun γ : d.Collection => γ j)
    (measurableSet_inr_image.mpr hP.compl)).compl

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
private theorem measurableSet_slot_shape (j : J) (s : Shape J d.budget) :
    MeasurableSet {γ : d.Collection | ∃ g, γ j = Sum.inr g ∧ g.1 = s} := by
  have : {γ : d.Collection | ∃ g, γ j = Sum.inr g ∧ g.1 = s} =
      (fun γ : d.Collection => γ j) ⁻¹' (Sum.inr '' {g : d.Word | g.1 = s}) := by
    ext γ
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_image]
    exact ⟨fun ⟨g, a, b⟩ => ⟨g, b, a.symm⟩, fun ⟨g, a, b⟩ => ⟨g, b.symm, a⟩⟩
  rw [this]
  exact (measurable_pi_apply j : Measurable fun γ : d.Collection => γ j)
    (measurableSet_inr_image.mpr (measurableSet_shape fun t => t = s))

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
private theorem forall_memberList (γ : d.Collection) (P : d.Word → Prop) :
    (∀ g ∈ memberList γ, P g) ↔ ∀ j g, γ j = Sum.inr g → P g := by
  classical
  have hm : ∀ g : d.Word, g ∈ memberList γ ↔ ∃ j, γ j = Sum.inr g := by
    intro g
    simp only [memberList, List.mem_filterMap, Finset.mem_sort]
    constructor
    · rintro ⟨j, -, hj⟩
      exact ⟨j, Sum.getRight?_eq_some_iff.mp hj⟩
    · rintro ⟨j, hj⟩
      exact ⟨j, by simp [members, hj], by simp [hj]⟩
  exact ⟨fun h j g hj => h g ((hm g).mpr ⟨j, hj⟩),
    fun h g hg => let ⟨j, hj⟩ := (hm g).mp hg; h j g hj⟩

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
/-- The birth rate is jointly measurable in the retained collection and the word. -/
theorem measurable_rate (hN : ∀ j, (d.rules j).Normalized)
    (hjac : ∀ j, Measurable fun z : (d.rules j).Mark × State X Y n => d.invJac j z.1 z.2)
    (hcut : ∀ z, Measurable (d.cutoff z)) (hE' : Measurable d.energy)
    {E : Set d.Word} (hE : MeasurableSet E) (r : State X Y n) :
    Measurable fun z : d.Collection × d.Word => d.rate E r z.1 z.2 := by
  classical
  have hw := measurable_localWeight hN hjac hcut r
  have hpos : MeasurableSet {g : d.Word | g ∉ E ∧ 0 < d.localWeight g r} :=
    hE.compl.inter (measurableSet_lt measurable_const hw)
  have hactive : MeasurableSet {γ : d.Collection | d.active E r γ} := by
    have he : {γ : d.Collection | d.active E r γ} = {γ | r ∈ d.chart ∧
        ((∀ j g, γ j = Sum.inr g → g.IsHistory d.cap ∧ j ∈ g.1.failures ∧
          ∀ k ∈ g.1.failures, j ≤ k) ∧
        ∀ j k, j ≠ k → ∀ s t : Shape J d.budget, ¬Disjoint s.1 t.1 →
          (∃ g, γ j = Sum.inr g ∧ g.1 = s) → ¬∃ h, γ k = Sum.inr h ∧ h.1 = t) ∧
        ∀ j g, γ j = Sum.inr g → g ∉ E ∧ 0 < d.localWeight g r} := by
      ext γ
      refine and_congr Iff.rfl (and_congr (and_congr Iff.rfl ?_)
        (forall_memberList γ fun g => g ∉ E ∧ 0 < d.localWeight g r))
      constructor
      · rintro h j k hjk s t hst ⟨g, hg, rfl⟩ ⟨f, hf, rfl⟩
        exact hst (h j k g f hjk hg hf)
      · intro h j k g f hjk hg hf
        by_contra hc
        exact h j k hjk g.1 f.1 hc ⟨g, hg, rfl⟩ ⟨f, hf, rfl⟩
    rw [he]
    refine Measurable.setOf (Measurable.and measurable_const
      (Measurable.and (Measurable.and ?_ ?_) ?_))
    · refine Measurable.forall fun j => (measurableSet_slot j ?_).mem
      exact measurableSet_isHistory.inter (measurableSet_shape fun s =>
        j ∈ s.failures ∧ ∀ k ∈ s.failures, j ≤ k)
    · refine Measurable.forall fun j => Measurable.forall fun k =>
        Measurable.forall fun _ => Measurable.forall fun s =>
          Measurable.forall fun t => Measurable.forall fun _ => ?_
      exact (measurableSet_slot_shape j s).mem.imp (measurableSet_slot_shape k t).mem.not
    · exact Measurable.forall fun j => (measurableSet_slot j hpos).mem
  have hcompat : MeasurableSet {z : d.Collection × d.Word |
      ∀ h ∈ memberList z.1, z.2.compatible h} := by
    have he : {z : d.Collection × d.Word | ∀ h ∈ memberList z.1, z.2.compatible h} =
        {z | ∀ j, ∀ s t : Shape J d.budget, ¬Disjoint s.1 t.1 →
          z.2.1 = s → ¬∃ h, z.1 j = Sum.inr h ∧ h.1 = t} := by
      ext z
      refine (forall_memberList z.1 fun h => z.2.compatible h).trans ?_
      constructor
      · rintro h j s t hst rfl ⟨f, hf, rfl⟩
        exact hst (h j f hf)
      · intro h j f hf
        by_contra hc
        exact h j z.2.1 f.1 hc rfl ⟨f, hf, rfl⟩
    rw [he]
    refine Measurable.setOf (Measurable.forall fun j => Measurable.forall fun s =>
      Measurable.forall fun t => Measurable.forall fun _ => ?_)
    exact (measurable_snd (measurableSet_shape fun u => u = s)).mem.imp
      (measurable_fst (measurableSet_slot_shape j t)).mem.not
  have hexp : Measurable fun γ : d.Collection => d.exponent r γ :=
    ((hE'.comp (measurable_collection_undo hN r)).sub measurable_const).const_mul _
  unfold StepData.rate
  refine Measurable.ite ?_ ((hw.comp measurable_snd).mul
    ((hexp.comp measurable_insert).sub (hexp.comp measurable_fst)).exp) measurable_const
  -- the pairs for which the word can be added to the collection
  exact (measurable_fst hactive).inter ((measurable_snd measurableSet_isHistory).inter
    ((measurable_snd hE.compl).inter
      ((measurable_snd (measurableSet_lt measurable_const hw)).inter hcompat)))

end SigmaModel.HistoryBirthRates
