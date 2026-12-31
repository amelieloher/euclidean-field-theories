module

public import SigmaModel.Proofs.Tilt.SharedSplit.Count

/-!
# Measurability of the shared run, for `TiltSharedSplit` (P2:L5679–5693)

There is no measurable structure on lists of attempts. A run is split into its pattern (at each
attempt the label and whether it failed), which takes countably many values, and its state, which
is a measurable function of the initial state and the seeds. The pending set, the number of
attempts at a label and the failures are functions of the pattern. Hence the split event is
measurable.
-/

@[expose] public section

open MeasureTheory SigmaModel.Compact SigmaModel.Tilt SigmaModel.Hist

namespace SigmaModel.TiltSharedSplit

/-- A function which agrees on each set of a countable measurable cover with a measurable
function is measurable. -/
theorem measurable_of_cover {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β] [Countable ι]
    {f : α → β} (s : ι → Set α) (F : ι → α → β) (hs : ∀ i, MeasurableSet (s i))
    (hcover : ∀ a, ∃ i, a ∈ s i) (hF : ∀ i, Measurable (F i)) (h : ∀ i, ∀ a ∈ s i, f a = F i a) :
    Measurable f := by
  intro t ht
  have e : f ⁻¹' t = ⋃ i, s i ∩ F i ⁻¹' t := by
    ext a
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro ha
      obtain ⟨i, hi⟩ := hcover a
      exact ⟨i, hi, h i a hi ▸ ha⟩
    · rintro ⟨i, hi, ha⟩
      exact (h i a hi).symm ▸ ha
  rw [e]
  exact MeasurableSet.iUnion fun i => (hs i).inter (hF i ht)

noncomputable section run

variable {X Y B J : Type} [Fintype X] [Fintype Y] [Fintype B] [DecidableEq B]
  [Fintype J] [LinearOrder J] {n : ℕ} (d : StepData X Y B J n) {Ω : J → Type}
  (out : ∀ j, State X Y n × Ω j → Unit ⊕ (d.rules j).Mark)
  (differ : ∀ j, Set ((State X Y n × State X Y n) × Ω j)) (S : Finset J)

/-- The labels of a list of attempts and whether they failed. -/
def pattern (l : List (Attempt d.rules)) : List (J × Bool) := l.map fun a => (a.1, a.2.isSome)

/-- The pending set, read from the pattern. -/
def pendingPat (p : List (J × Bool)) : Finset J :=
  p.foldl (fun A a => if a.2 then A ∪ (neighbours d.rules a.1 ∩ S) else A.erase a.1) S

/-- The seed which the next attempt at `j` reads, after the pattern `p`. -/
def seedIndex (p : List (J × Bool)) (j : J) : Fin (d.budget+1) :=
  Fin.ofNat (d.budget+1) (p.filter fun a => a.1 = j).length

/-- The failed labels of a pattern. -/
def failPat (p : List (J × Bool)) : Finset J := ((p.filter (·.2)).map Prod.fst).toFinset

omit [Fintype X] [Fintype Y] [Fintype B] in
theorem pendingAfter_eq (l : List (Attempt d.rules)) :
    pendingAfter d S l = pendingPat d S (pattern d l) := by
  unfold pendingAfter pendingPat pattern
  rw [List.foldl_map]
  congr 1
  funext A a
  obtain ⟨j, _ | mark⟩ := a <;> rfl

omit [Fintype X] [Fintype Y] [Fintype B] [Fintype J] in
theorem attemptsOf_eq (l : List (Attempt d.rules)) (j : J) :
    attemptsOf d l j = ((pattern d l).filter fun a => a.1 = j).length := by
  unfold attemptsOf pattern
  rw [List.filter_map, List.length_map]
  rfl

omit [Fintype X] [Fintype Y] [Fintype B] [Fintype J] in
theorem failuresOf_eq (l : List (Attempt d.rules)) :
    failuresOf d l = failPat (pattern d l) := by
  unfold failuresOf failPat pattern
  rw [List.filter_map, List.map_map]
  rfl

/-- The state after the outcome `o` of an attempt at `j`. -/
def act (j : J) (p : (Unit ⊕ (d.rules j).Mark) × State X Y n) : State X Y n :=
  Sum.elim (fun _ => p.2) (fun mark => (d.rules j).map mark p.2) p.1

omit [Fintype X] [Fintype Y] [Fintype B] [Fintype J] [LinearOrder J] in
theorem attemptMap_getRight (j : J) (o : Unit ⊕ (d.rules j).Mark) (s : State X Y n) :
    attemptMap (⟨j, o.getRight?⟩ : Attempt d.rules) s = act d j (o, s) := by
  cases o <;> rfl

omit [Fintype X] [Fintype Y] [Fintype B] [Fintype J] [LinearOrder J] in
theorem measurable_act (hr : ∀ j, (d.rules j).Normalized) (j : J) : Measurable (act d j) := by
  have hmap : Measurable fun q : (d.rules j).Mark × State X Y n => (d.rules j).map q.1 q.2 :=
    (hr j).2.2.2.2.1
  have h : Measurable (Sum.elim (fun q : Unit × State X Y n => q.2)
      (fun q : (d.rules j).Mark × State X Y n => (d.rules j).map q.1 q.2)) :=
    measurable_snd.sumElim hmap
  have e : act d j = Sum.elim (fun q : Unit × State X Y n => q.2)
      (fun q : (d.rules j).Mark × State X Y n => (d.rules j).map q.1 q.2) ∘
        MeasurableEquiv.sumProdDistrib Unit (d.rules j).Mark (State X Y n) := by
    funext p
    obtain ⟨_ | _, s⟩ := p <;> rfl
  rw [e]
  exact h.comp (MeasurableEquiv.sumProdDistrib _ _ _).measurable

variable [∀ j, MeasurableSpace (Ω j)]

omit [Fintype X] [Fintype Y] [Fintype B] in
theorem measurableSet_nextLabel (A : Finset J) (o : Option J) :
    MeasurableSet {p : J → ℝ | nextLabel p A = o} := by
  have hsome : ∀ j : J, MeasurableSet {p : J → ℝ | nextLabel p A = some j} := by
    intro j
    have e : {p : J → ℝ | nextLabel p A = some j} = {p | HistoryRunLaw.Least p A j} := by
      ext p
      constructor
      · intro h
        replace h : nextLabel p A = some j := h
        unfold nextLabel at h
        split_ifs at h with hA
        exact Option.some.inj h ▸ hA.choose_spec
      · intro h
        have hA : ∃ j ∈ A, ∀ k ∈ A, p j < p k ∨ (p j = p k ∧ j ≤ k) := ⟨j, h⟩
        change nextLabel p A = some j
        unfold nextLabel
        rw [dite_eq_left hA]
        exact congrArg some (HistoryRunLaw.least_unique hA.choose_spec h)
    rw [e]
    by_cases hj : j ∈ A
    swap
    · have : {p : J → ℝ | HistoryRunLaw.Least p A j} = ∅ :=
        Set.eq_empty_of_forall_notMem fun p h => hj h.1
      rw [this]
      exact MeasurableSet.empty
    have : {p : J → ℝ | HistoryRunLaw.Least p A j} =
        ⋂ k ∈ A, ({p | p j < p k} ∪ ({p | p j = p k} ∩ {_p | j ≤ k})) := by
      ext p
      simp only [HistoryRunLaw.Least, hj, true_and, Set.mem_ofPred_eq, Set.mem_iInter,
        Set.mem_union, Set.mem_inter_iff]
    rw [this]
    refine Finset.measurableSet_biInter _ fun k _ => ?_
    exact (measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply k)).union
      ((measurableSet_eq_fun (measurable_pi_apply j) (measurable_pi_apply k)).inter
        (MeasurableSet.const _))
  cases o with
  | some j => exact hsome j
  | none =>
    have e : {p : J → ℝ | nextLabel p A = none} = (⋃ j, {p | nextLabel p A = some j})ᶜ := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
      exact Option.eq_none_iff_forall_ne_some
    rw [e]
    exact (MeasurableSet.iUnion hsome).compl

omit [Fintype X] [Fintype Y] [Fintype B] in
/-- The pattern and the state of the first `k` attempts are measurable. -/
theorem measurable_run (hr : ∀ j, (d.rules j).Normalized) (hout : ∀ j, Measurable (out j))
    (k : ℕ) :
    (∀ p, MeasurableSet {z : State X Y n × Seeds J Ω d.budget |
      pattern d (sharedRun d out S z.2 z.1 k) = p}) ∧
    Measurable fun z : State X Y n × Seeds J Ω d.budget =>
      runState z.1 (sharedRun d out S z.2 z.1 k) := by
  induction k with
  | zero => exact ⟨fun p => MeasurableSet.const ([] = p), measurable_fst⟩
  | succ k ih =>
    obtain ⟨hpat, hst⟩ := ih
    set st := fun z : State X Y n × Seeds J Ω d.budget =>
      runState z.1 (sharedRun d out S z.2 z.1 k) with hstdef
    -- the values of the pattern and of the next label
    set E : List (J × Bool) × Option J → Set (State X Y n × Seeds J Ω d.budget) := fun i =>
      {z | pattern d (sharedRun d out S z.2 z.1 k) = i.1} ∩
        {z | nextLabel z.2.1 (pendingPat d S i.1) = i.2} with hEdef
    have hE : ∀ i, MeasurableSet (E i) := fun i =>
      (hpat i.1).inter ((measurable_fst.comp measurable_snd) (measurableSet_nextLabel _ i.2))
    have hcover : ∀ z, ∃ i, z ∈ E i := fun z =>
      ⟨(pattern d (sharedRun d out S z.2 z.1 k),
        nextLabel z.2.1 (pendingPat d S (pattern d (sharedRun d out S z.2 z.1 k)))), rfl, rfl⟩
    have hmem : ∀ i, ∀ z ∈ E i,
        nextLabel z.2.1 (pendingAfter d S (sharedRun d out S z.2 z.1 k)) = i.2 := by
      intro i z hz
      rw [pendingAfter_eq, show pattern d (sharedRun d out S z.2 z.1 k) = i.1 from hz.1]
      exact hz.2
    -- the outcome of the next attempt
    set o := fun (p : List (J × Bool)) (j : J) (z : State X Y n × Seeds J Ω d.budget) =>
      out j (st z, z.2.2 j (seedIndex d p j)) with hodef
    have ho : ∀ p j, Measurable (o p j) := fun p j =>
      (hout j).comp (hst.prodMk ((measurable_pi_apply _).comp
        ((measurable_pi_apply j).comp (measurable_snd.comp measurable_snd))))
    have hstep : ∀ i j, i.2 = some j → ∀ z ∈ E i, sharedRun d out S z.2 z.1 (k+1) =
        sharedRun d out S z.2 z.1 k ++ [⟨j, (o i.1 j z).getRight?⟩] := by
      intro i j hj z hz
      have h := (hmem i z hz).trans hj
      rw [sharedRun]
      simp only [h]
      rw [attemptsOf_eq, show pattern d (sharedRun d out S z.2 z.1 k) = i.1 from hz.1]
      rfl
    have hstop : ∀ i, i.2 = none → ∀ z ∈ E i,
        sharedRun d out S z.2 z.1 (k+1) = sharedRun d out S z.2 z.1 k := by
      intro i hi z hz
      have h := (hmem i z hz).trans hi
      rw [sharedRun]
      simp only [h]
    refine ⟨fun q => ?_, ?_⟩
    · have hbit : Measurable fun u : State X Y n × Seeds J Ω d.budget =>
          pattern d (sharedRun d out S u.2 u.1 (k+1)) = q := by
        refine measurable_of_cover E (fun i z => match i.2 with
          | none => i.1 = q
          | some j => i.1 ++ [(j, (o i.1 j z).isRight)] = q) hE hcover (fun i => ?_)
          (fun i z hz => ?_)
        · obtain ⟨p, _ | j⟩ := i
          · exact measurable_const
          · have h : Measurable fun z => (o p j z).isRight := by
              have e : (Sum.isRight : Unit ⊕ (d.rules j).Mark → Bool) =
                  Sum.elim (fun _ => false) (fun _ => true) := by
                funext u
                cases u <;> rfl
              have h₁ : Measurable fun _ : Unit => false := measurable_const
              have h₂ : Measurable fun _ : (d.rules j).Mark => true := measurable_const
              exact (e ▸ h₁.sumElim h₂).comp (ho p j)
            exact (Measurable.of_discrete (f := fun b : Bool => p ++ [(j, b)] = q)).comp h
        · obtain ⟨p, _ | j⟩ := i
          · rw [hstop (p, none) rfl z hz]
            exact congrArg (· = q) hz.1
          · rw [hstep (p, some j) j rfl z hz]
            unfold pattern
            have hbit : ∀ u : Unit ⊕ (d.rules j).Mark, u.getRight?.isSome = u.isRight :=
              fun u => by cases u <;> rfl
            rw [List.map_append, List.map_cons, List.map_nil, hbit]
            have h := hz.1
            unfold pattern at h
            rw [h]
      exact measurableSet_setOfPred.mpr hbit
    · refine measurable_of_cover E (fun i z => match i.2 with
        | none => st z
        | some j => act d j (o i.1 j z, st z)) hE hcover (fun i => ?_) (fun i z hz => ?_)
      · obtain ⟨p, _ | j⟩ := i
        · exact hst
        · exact (measurable_act d hr j).comp ((ho p j).prodMk hst)
      · obtain ⟨p, _ | j⟩ := i
        · rw [hstop (p, none) rfl z hz]
        · rw [hstep (p, some j) j rfl z hz]
          change _ = act d j (o p j z, st z)
          rw [← attemptMap_getRight]
          simp [hstdef, runState]

omit [Fintype X] [Fintype Y] [Fintype B] in
/-- The event that the attempt after the first `k` may differ is measurable. -/
theorem measurableSet_differsAt (hr : ∀ j, (d.rules j).Normalized)
    (hout : ∀ j, Measurable (out j)) (hdiffer : ∀ j, MeasurableSet (differ j)) (k : ℕ) :
    MeasurableSet {z : (State X Y n × State X Y n) × Seeds J Ω d.budget |
      differsAt d out differ S z.2 z.1.1 z.1.2 k} := by
  obtain ⟨hpat, hst⟩ := measurable_run d out S hr hout k
  have h₁ : Measurable fun z : (State X Y n × State X Y n) × Seeds J Ω d.budget =>
      (z.1.1, z.2) := (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have h₂ : Measurable fun z : (State X Y n × State X Y n) × Seeds J Ω d.budget =>
      (z.1.2, z.2) := (measurable_snd.comp measurable_fst).prodMk measurable_snd
  have e : {z : (State X Y n × State X Y n) × Seeds J Ω d.budget |
        differsAt d out differ S z.2 z.1.1 z.1.2 k} =
      ⋃ p : List (J × Bool), ⋃ j : J,
        {z | pattern d (sharedRun d out S z.2 z.1.1 k) = p} ∩
        {z | nextLabel z.2.1 (pendingPat d S p) = some j} ∩
        {z | ((runState z.1.1 (sharedRun d out S z.2 z.1.1 k),
              runState z.1.2 (sharedRun d out S z.2 z.1.2 k)),
            z.2.2 j (seedIndex d p j)) ∈ differ j} := by
    ext z
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    unfold differsAt
    dsimp only
    rw [pendingAfter_eq]
    constructor
    · intro h
      split at h
      · exact h.elim
      · next j hj =>
        rw [attemptsOf_eq] at h
        exact ⟨_, j, ⟨rfl, hj⟩, h⟩
    · rintro ⟨p, j, ⟨rfl, hj⟩, h⟩
      simp only [hj]
      rw [attemptsOf_eq]
      exact h
  rw [e]
  refine MeasurableSet.iUnion fun p => MeasurableSet.iUnion fun j => ?_
  refine ((h₁ (hpat p)).inter
    ((measurable_fst.comp measurable_snd) (measurableSet_nextLabel _ _))).inter ?_
  exact (((hst.comp h₁).prodMk (hst.comp h₂)).prodMk ((measurable_pi_apply _).comp
    ((measurable_pi_apply j).comp (measurable_snd.comp measurable_snd)))) (hdiffer j)

end run

end SigmaModel.TiltSharedSplit
