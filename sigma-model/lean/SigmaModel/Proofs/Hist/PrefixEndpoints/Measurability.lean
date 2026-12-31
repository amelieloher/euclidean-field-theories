module

public import SigmaModel.Proofs.Hist.PrefixEndpoints.Order
public import SigmaModel.Proofs.Hist.PrefixEndpoints.Transfer

/-!
# `HistoryPrefixEndpoints`: measurability of the run law

The set of valid complete words and the forward density are measurable, so that
almost every run is valid and has positive factors.
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist

open SigmaModel.HistoryPrefixEndpoints (index_snd)

namespace SigmaModel.HistoryPrefixRun

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  {d : StepData X Y (Site R R) J n}

private theorem measurableSet_sigma {ι : Type*} {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
    (s : Set (Sigma β)) (h : ∀ i, MeasurableSet (Sigma.mk i ⁻¹' s)) : MeasurableSet s :=
  MeasurableSpace.measurableSet_iInf.mpr h

private theorem measurableEmbedding_sigmaMk {ι : Type*} {β : ι → Type*}
    [∀ i, MeasurableSpace (β i)] (i : ι) : MeasurableEmbedding (Sigma.mk (β := β) i) := by
  refine ⟨sigma_mk_injective, fun s hs => ?_, fun {s} hs => ?_⟩
  · exact MeasurableSpace.measurableSet_iInf.mp hs i
  · refine measurableSet_sigma _ fun k => ?_
    by_cases h : k = i
    · subst h
      rwa [Set.preimage_image_eq _ sigma_mk_injective]
    · have : Sigma.mk k ⁻¹' (Sigma.mk (β := β) i '' s) = ∅ := by
        ext x
        simp [Ne.symm h]
      rw [this]
      exact MeasurableSet.empty

private theorem measurable_prod_sigma {α γ ι : Type*} [Countable ι] {β : ι → Type*}
    [MeasurableSpace α] [MeasurableSpace γ] [∀ i, MeasurableSpace (β i)]
    (f : α × Sigma β → γ) (h : ∀ i, Measurable fun p : α × β i => f (p.1, ⟨i, p.2⟩)) :
    Measurable f := by
  intro s hs
  have e : f ⁻¹' s = ⋃ i, Prod.map id (Sigma.mk (β := β) i) ''
      ((fun p : α × β i => f (p.1, ⟨i, p.2⟩)) ⁻¹' s) := by
    ext ⟨a, i, b⟩
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_image]
    constructor
    · intro hab
      exact ⟨i, (a, b), hab, rfl⟩
    · rintro ⟨k, ⟨a', b'⟩, hab, e⟩
      obtain ⟨rfl, e2⟩ := Prod.mk.inj e
      obtain ⟨rfl, e3⟩ := Sigma.mk.inj_iff.mp e2
      cases e3
      exact hab
  rw [e]
  exact MeasurableSet.iUnion fun i =>
    (MeasurableEmbedding.id.prodMap (measurableEmbedding_sigmaMk i)).measurableSet_image.mpr
      (h i hs)

private theorem measurable_isRight {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] :
    Measurable (Sum.isRight : α ⊕ β → Bool) := by
  have e : (Sum.isRight : α ⊕ β → Bool) = Sum.elim (fun _ => false) (fun _ => true) := by
    funext x
    cases x <;> rfl
  rw [e]
  exact Measurable.sumElim measurable_const measurable_const

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
private theorem pending_eq_flags (s : Shape J d.budget)
    (x : (s.1 → ℝ) × Marks d.rules s) (b : Fin s.2.1.val → Bool)
    (hb : ∀ i, (x.2 i).isRight = b i) (k : ℕ) :
    Word.pending (⟨s, x⟩ : d.Word) k =
      ((List.finRange s.2.1.val).take k).foldl (fun A i =>
        if b i = true then A ∪ (neighbours d.rules (s.2.2 i).1 ∩ s.1)
        else A.erase (s.2.2 i).1) s.1 := by
  have e : (Word.attempts (⟨s, x⟩ : d.Word)).take k =
      ((List.finRange s.2.1.val).take k).map (Word.attempt (⟨s, x⟩ : d.Word)) := by
    rw [List.map_take, ← List.ofFn_eq_map]
    rfl
  unfold Hist.Word.pending
  rw [e, List.foldl_map]
  congr 1
  funext A i
  rw [← hb i]
  have e : Word.attempt (⟨s, x⟩ : d.Word) i = ⟨(s.2.2 i).1, (x.2 i).getRight?⟩ := rfl
  rw [e]
  cases x.2 i <;> rfl

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem measurableSet_complete :
    MeasurableSet {g : d.Word | g.Valid ∧ g.1.1 = Finset.univ} := by
  refine measurableSet_sigma _ fun s => ?_
  by_cases hs : s.1 = Finset.univ
  swap
  · have : (Sigma.mk s ⁻¹' {g : d.Word | g.Valid ∧ g.1.1 = Finset.univ}) = ∅ := by
      ext x
      simp [hs]
    rw [this]
    exact MeasurableSet.empty
  let pr : ((s.1 → ℝ) × Marks d.rules s) → J → ℝ := fun x j =>
    if h : j ∈ s.1 then x.1 ⟨j, h⟩ else 0
  have hpr : ∀ j, Measurable fun x => pr x j := by
    intro j
    by_cases h : j ∈ s.1
    · simp only [pr, dite_eq_left h]
      exact (measurable_pi_apply _).comp measurable_fst
    · simp only [pr, dite_eq_right h]
      exact measurable_const
  let pend : (Fin s.2.1.val → Bool) → ℕ → Finset J := fun b k =>
    ((List.finRange s.2.1.val).take k).foldl (fun A i =>
      if b i = true then A ∪ (neighbours d.rules (s.2.2 i).1 ∩ s.1)
      else A.erase (s.2.2 i).1) s.1
  have e : (Sigma.mk s ⁻¹' {g : d.Word | g.Valid ∧ g.1.1 = Finset.univ}) =
      ⋃ b : Fin s.2.1.val → Bool, {x | ∀ i, (x.2 i).isRight = b i} ∩
        ((⋂ j ∈ s.1, {x | 0 ≤ pr x j} ∩ {x | pr x j ≤ 1}) ∩
          (⋂ i : Fin s.2.1.val, {_x | (s.2.2 i).1 ∈ pend b i.val ∧ b i = (s.2.2 i).2} ∩
            ⋂ k ∈ pend b i.val, {x | pr x (s.2.2 i).1 < pr x k} ∪
              ({x | pr x (s.2.2 i).1 = pr x k} ∩ {_x | (s.2.2 i).1 ≤ k})) ∩
          {_x | pend b s.2.1.val = ∅}) := by
    ext x
    have key : ∀ b : Fin s.2.1.val → Bool, (∀ i, (x.2 i).isRight = b i) →
        (Word.Valid (⟨s, x⟩ : d.Word) ↔
          (∀ j ∈ s.1, 0 ≤ pr x j ∧ pr x j ≤ 1) ∧
          (∀ i : Fin s.2.1.val, ((s.2.2 i).1 ∈ pend b i.val ∧ b i = (s.2.2 i).2) ∧
            ∀ k ∈ pend b i.val, pr x (s.2.2 i).1 < pr x k ∨
              (pr x (s.2.2 i).1 = pr x k ∧ (s.2.2 i).1 ≤ k)) ∧
          pend b s.2.1.val = ∅) := by
      intro b hb
      have hp : ∀ k, Word.pending (⟨s, x⟩ : d.Word) k = pend b k :=
        fun k => pending_eq_flags s x b hb k
      have hf : ∀ i : Fin s.2.1.val,
          ((Word.attempt (⟨s, x⟩ : d.Word) i).2.isSome) = b i := by
        intro i
        rw [← hb i]
        change (x.2 i).getRight?.isSome = _
        cases x.2 i <;> rfl
      unfold Hist.Word.Valid
      refine and_congr Iff.rfl (and_congr (forall_congr' fun i => ?_) ?_)
      · change (s.2.2 i).1 ∈ Word.pending (⟨s, x⟩ : d.Word) i.val ∧ _ ∧
          (∀ k ∈ Word.pending (⟨s, x⟩ : d.Word) i.val, _) ↔ _
        rw [hp, hf, and_assoc]
        rfl
      · change Word.pending (⟨s, x⟩ : d.Word) s.2.1.val = ∅ ↔ _
        rw [hp]
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, hs, and_true, Set.mem_iUnion,
      Set.mem_inter_iff, Set.mem_iInter, Set.mem_union]
    constructor
    · intro hv
      refine ⟨fun i => (x.2 i).isRight, fun _ => rfl, ?_⟩
      have := (key _ fun _ => rfl).mp hv
      simp only [hs] at this
      exact ⟨⟨this.1, this.2.1⟩, this.2.2⟩
    · rintro ⟨b, hb, ⟨h1, h2⟩, h3⟩
      refine (key b hb).mpr ⟨?_, h2, h3⟩
      simpa only [hs] using h1
  rw [e]
  refine MeasurableSet.iUnion fun b => MeasurableSet.inter ?_ ?_
  · have : {x : (s.1 → ℝ) × Marks d.rules s | ∀ i, (x.2 i).isRight = b i} =
        ⋂ i, (fun x => (x.2 i).isRight) ⁻¹' {b i} := by
      ext x
      simp
    rw [this]
    refine MeasurableSet.iInter fun i => ?_
    exact (measurable_isRight.comp ((measurable_pi_apply i).comp measurable_snd))
      (measurableSet_singleton _)
  refine MeasurableSet.inter (MeasurableSet.inter ?_ ?_) (MeasurableSet.const _)
  · refine MeasurableSet.biInter (Set.to_countable _) fun j _ => ?_
    exact (measurableSet_le measurable_const (hpr j)).inter
      (measurableSet_le (hpr j) measurable_const)
  · refine MeasurableSet.iInter fun i => (MeasurableSet.const _).inter ?_
    refine MeasurableSet.biInter (Finset.countable_toSet _) fun k _ => ?_
    exact (measurableSet_lt (hpr _) (hpr _)).union
      ((measurableSet_eq_fun (hpr _) (hpr _)).inter (MeasurableSet.const _))

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
private theorem measurable_attempt (hd : ∀ j, (d.rules j).Normalized) (j : J) :
    Measurable fun y : (Unit ⊕ (d.rules j).Mark) × State X Y n =>
      attemptMap (rules := d.rules) ⟨j, y.1.getRight?⟩ y.2 := by
  have := (hd j).1
  have hne : Nonempty (d.rules j).Mark := nonempty_of_isProbabilityMeasure (d.rules j).reference
  let m : Unit ⊕ (d.rules j).Mark → (d.rules j).Mark :=
    Sum.elim (fun _ => Classical.choice hne) id
  have hm : Measurable m := Measurable.sumElim measurable_const measurable_id
  have e : (fun y : (Unit ⊕ (d.rules j).Mark) × State X Y n =>
      attemptMap (rules := d.rules) ⟨j, y.1.getRight?⟩ y.2) = fun y =>
      if y.1.isRight = true then (d.rules j).map (m y.1) y.2 else y.2 := by
    funext ⟨x, r⟩
    cases x <;> rfl
  rw [e]
  refine Measurable.ite ?_ ?_ measurable_snd
  · exact (measurable_isRight.comp measurable_fst) (measurableSet_singleton true)
  · exact (hd j).2.2.2.2.1.comp ((hm.comp measurable_fst).prodMk measurable_snd)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem measurable_forwardDensity (hd : ∀ j, (d.rules j).Normalized) (F : Finset (J × ℕ)) :
    Measurable fun z : State X Y n × d.Word => d.forwardDensity F z.1 z.2 := by
  refine measurable_prod_sigma _ fun s => ?_
  let fac : Fin s.2.1.val → State X Y n × ((s.1 → ℝ) × Marks d.rules s) → ℝ := fun i p =>
    if d.index (⟨s, p.2⟩ : d.Word) i ∈ F then
      (if (Word.attempt (⟨s, p.2⟩ : d.Word) i).2.isNone = true then 1 else 0)
    else match (p.2.2 i).getRight? with
      | none => (d.rules (s.2.2 i).1).pass
          (runState p.1 ((Word.attempts (⟨s, p.2⟩ : d.Word)).take i.val))
      | some mark => (d.rules (s.2.2 i).1).fail
          (runState p.1 ((Word.attempts (⟨s, p.2⟩ : d.Word)).take i.val), mark)
  have eprod : (fun p : State X Y n × ((s.1 → ℝ) × Marks d.rules s) =>
      d.forwardDensity F p.1 ⟨s, p.2⟩) = fun p => ∏ i : Fin s.2.1.val, fac i p := by
    funext p
    unfold StepData.forwardDensity
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [fac]
    split_ifs with h1 h2
    · rfl
    · rfl
    · split
      · rename_i h
        have h' : (p.2.2 i).getRight? = none := h
        rw [h']
        rfl
      · rename_i mark h
        have h' : (p.2.2 i).getRight? = some mark := h
        rw [h']
        rfl
  change Measurable fun p : State X Y n × ((s.1 → ℝ) × Marks d.rules s) =>
    d.forwardDensity F p.1 ⟨s, p.2⟩
  rw [eprod]
  refine Finset.measurable_prod _ fun i _ => ?_
  have hrun : ∀ l : List (Fin s.2.1.val),
      ∀ h : State X Y n × ((s.1 → ℝ) × Marks d.rules s) → State X Y n, Measurable h →
      Measurable fun p => runState (h p) (l.map (Word.attempt (⟨s, p.2⟩ : d.Word))) := by
    intro l
    induction l with
    | nil => exact fun h hh => hh
    | cons a l ih =>
      intro h hh
      refine ih (fun p => attemptMap (Word.attempt (⟨s, p.2⟩ : d.Word) a) (h p)) ?_
      exact (measurable_attempt hd (s.2.2 a).1).comp
        (((measurable_pi_apply a).comp (measurable_snd.comp measurable_snd)).prodMk hh)
  have hpre : Measurable fun p : State X Y n × ((s.1 → ℝ) × Marks d.rules s) =>
      runState p.1 ((Word.attempts (⟨s, p.2⟩ : d.Word)).take i.val) := by
    have e : ∀ x : (s.1 → ℝ) × Marks d.rules s,
        (Word.attempts (⟨s, x⟩ : d.Word)).take i.val =
          ((List.finRange s.2.1.val).take i.val).map (Word.attempt (⟨s, x⟩ : d.Word)) := by
      intro x
      rw [List.map_take, ← List.ofFn_eq_map]
      rfl
    simp only [e]
    exact hrun _ _ measurable_fst
  have hright : Measurable fun p : State X Y n × ((s.1 → ℝ) × Marks d.rules s) =>
      (p.2.2 i).isRight :=
    measurable_isRight.comp ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd))
  have hfac : Measurable fun p : State X Y n × ((s.1 → ℝ) × Marks d.rules s) =>
      match (p.2.2 i).getRight? with
      | none => (d.rules (s.2.2 i).1).pass
          (runState p.1 ((Word.attempts (⟨s, p.2⟩ : d.Word)).take i.val))
      | some mark => (d.rules (s.2.2 i).1).fail
          (runState p.1 ((Word.attempts (⟨s, p.2⟩ : d.Word)).take i.val), mark) := by
    have := (hd (s.2.2 i).1).1
    have hne : Nonempty (d.rules (s.2.2 i).1).Mark :=
      nonempty_of_isProbabilityMeasure (d.rules (s.2.2 i).1).reference
    let m : Unit ⊕ (d.rules (s.2.2 i).1).Mark → (d.rules (s.2.2 i).1).Mark :=
      Sum.elim (fun _ => Classical.choice hne) id
    have hm : Measurable m := Measurable.sumElim measurable_const measurable_id
    have e : (fun p : State X Y n × ((s.1 → ℝ) × Marks d.rules s) =>
        match (p.2.2 i).getRight? with
        | none => (d.rules (s.2.2 i).1).pass
            (runState p.1 ((Word.attempts (⟨s, p.2⟩ : d.Word)).take i.val))
        | some mark => (d.rules (s.2.2 i).1).fail
            (runState p.1 ((Word.attempts (⟨s, p.2⟩ : d.Word)).take i.val), mark)) =
        fun p => if (p.2.2 i).isRight = true then
          (d.rules (s.2.2 i).1).fail
            (runState p.1 ((Word.attempts (⟨s, p.2⟩ : d.Word)).take i.val), m (p.2.2 i))
        else (d.rules (s.2.2 i).1).pass
          (runState p.1 ((Word.attempts (⟨s, p.2⟩ : d.Word)).take i.val)) := by
      funext p
      cases p.2.2 i <;> rfl
    rw [e]
    refine Measurable.ite (hright (measurableSet_singleton true)) ?_
      ((hd _).2.2.1.comp hpre)
    exact (hd _).2.2.2.1.comp (hpre.prodMk
      (hm.comp ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd))))
  by_cases hF : (⟨(s.2.2 i).1, (Finset.univ.filter fun p : Fin s.2.1.val =>
      p < i ∧ (s.2.2 p).1 = (s.2.2 i).1).card + 1⟩ : J × ℕ) ∈ F
  · have e : ∀ p : State X Y n × ((s.1 → ℝ) × Marks d.rules s),
        d.index (⟨s, p.2⟩ : d.Word) i ∈ F := by
      intro p
      have : d.index (⟨s, p.2⟩ : d.Word) i = ((s.2.2 i).1,
          (Finset.univ.filter fun q : Fin s.2.1.val =>
            q < i ∧ (s.2.2 q).1 = (s.2.2 i).1).card + 1) :=
        Prod.ext rfl (index_snd (d := d) ⟨s, p.2⟩ i)
      rw [this]
      exact hF
    simp only [fac, e, ite_true]
    change Measurable fun p : State X Y n × ((s.1 → ℝ) × Marks d.rules s) =>
      if (p.2.2 i).getRight?.isNone = true then (1 : ℝ) else 0
    have e' : (fun p : State X Y n × ((s.1 → ℝ) × Marks d.rules s) =>
        if (p.2.2 i).getRight?.isNone = true then (1 : ℝ) else 0) =
        fun p => if (p.2.2 i).isRight = true then 0 else 1 := by
      funext p
      cases p.2.2 i <;> rfl
    rw [e']
    exact Measurable.ite (hright (measurableSet_singleton true)) measurable_const
      measurable_const
  · have e : ∀ p : State X Y n × ((s.1 → ℝ) × Marks d.rules s),
        d.index (⟨s, p.2⟩ : d.Word) i ∉ F := by
      intro p
      have : d.index (⟨s, p.2⟩ : d.Word) i = ((s.2.2 i).1,
          (Finset.univ.filter fun q : Fin s.2.1.val =>
            q < i ∧ (s.2.2 q).1 = (s.2.2 i).1).card + 1) :=
        Prod.ext rfl (index_snd (d := d) ⟨s, p.2⟩ i)
      rw [this]
      exact hF
    simp only [fac, e, ite_false]
    exact hfac

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [LinearOrder J] [NeZero R] in
theorem isFinite_wordReference (hd : ∀ j, (d.rules j).Normalized) :
    IsFiniteMeasure (wordReference (rules := d.rules) (budget := d.budget)) := by
  have : IsFiniteMeasure priorityReference := by
    unfold priorityReference
    exact isFiniteMeasure_restrict.mpr (by simp)
  have h : ∀ s : Shape J d.budget, IsFiniteMeasure
      (((Measure.pi fun _ : s.1 => priorityReference).prod
        (Measure.pi (markReference (rules := d.rules) s))).map
          (Sigma.mk (β := fun s : Shape J d.budget => (s.1 → ℝ) × Marks d.rules s) s)) := by
    intro s
    have : ∀ i, IsFiniteMeasure (markReference (rules := d.rules) s i) := by
      intro i
      have := (hd (s.2.2 i).1).1
      unfold markReference
      split_ifs <;> infer_instance
    infer_instance
  unfold wordReference
  rw [Measure.sum_fintype]
  infer_instance

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
/-- Almost every run is a valid complete word from a positive input with positive factors. -/
theorem ae_run [NeZero n] (hd : ∀ j, (d.rules j).Normalized) (F : Finset (J × ℕ))
    (hw : Measurable d.inWeight) :
    ∀ᵐ z ∂d.runLaw F, 0 < d.inWeight z.1 ∧ (z.2.Valid ∧ z.2.1.1 = Finset.univ) ∧
      0 < d.forwardDensity F z.1 z.2 := by
  have := isFinite_wordReference hd
  unfold StepData.runLaw StepData.restrictedRunLaw
  have hf : Measurable fun z : State X Y n × d.Word =>
      ENNReal.ofReal (d.forwardDensity F z.1 z.2) :=
    ENNReal.measurable_ofReal.comp (measurable_forwardDensity hd F)
  rw [ae_withDensity_iff hf]
  have h1 : ∀ᵐ r ∂d.input, 0 < d.inWeight r := by
    unfold StepData.input SigmaModel.normalize
    refine Measure.ae_smul_measure ?_ _
    have hm : Measurable fun r => ENNReal.ofReal (d.inWeight r) :=
      ENNReal.measurable_ofReal.comp hw
    rw [ae_withDensity_iff hm]
    exact Filter.Eventually.of_forall fun r h => ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr h)
  have h2 := (Measure.quasiMeasurePreserving_fst (μ := d.input)
    (ν := wordReference.restrict {g : d.Word | g.Valid ∧ g.1.1 = Finset.univ})).ae h1
  have h3 := (Measure.quasiMeasurePreserving_snd (μ := d.input)
    (ν := wordReference.restrict {g : d.Word | g.Valid ∧ g.1.1 = Finset.univ})).ae
    (ae_restrict_mem (μ := wordReference) (measurableSet_complete (d := d)))
  filter_upwards [h2, h3] with z hz2 hz3 hne
  exact ⟨hz2, hz3, ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr hne)⟩

end SigmaModel.HistoryPrefixRun
