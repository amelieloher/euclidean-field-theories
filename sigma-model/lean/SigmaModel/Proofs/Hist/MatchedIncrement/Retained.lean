module

public import SigmaModel.Proofs.Hist.MatchedIncrement.Decay

/-!
# Retained collections for `HistoryMatchedIncrement` (P2:L2139, L2176)

The retained sets are measurable, ties between priorities have measure zero, the members of
a valid collection are distinct, and undoing a collection changes spins on its sites only.
-/

open MeasureTheory SigmaModel.Compact SigmaModel.Hist

namespace SigmaModel.HistoryMatchedIncrement

@[expose] public section

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R] (d : StepData X Y (Site R R) J n)

/-- The pending labels, read from the success/failure pattern only. -/
noncomputable def pendingOf (s : Shape J d.budget) (b : Fin s.2.1.val → Bool) (k : ℕ) : Finset J :=
  ((List.ofFn fun i => ((s.2.2 i).1, b i)).take k).foldl (fun A a =>
    if a.2 then A ∪ (neighbours d.rules a.1 ∩ s.1) else A.erase a.1) s.1

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem pending_eq (g : d.Word) (k : ℕ) :
    Hist.Word.pending g k = pendingOf d g.1 (fun i => (g.2.2 i).isRight) k := by
  have h : (List.ofFn fun i => ((g.1.2.2 i).1, (g.2.2 i).isRight)) =
      (Hist.Word.attempts g).map fun a => (a.1, a.2.isSome) := by
    rw [Hist.Word.attempts, List.map_ofFn]
    congr 1
    funext i
    refine Prod.ext rfl ?_
    change (g.2.2 i).isRight = (g.2.2 i).getRight?.isSome
    cases g.2.2 i <;> rfl
  rw [pendingOf, h, ← List.map_take, List.foldl_map, Hist.Word.pending]
  congr 1
  funext A a
  rcases a with ⟨j, _ | mark⟩ <;> rfl

omit [Fintype J] [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem measurable_priority (s : Shape J d.budget) (j : J) :
    Measurable fun q : (s.1 → ℝ) × Marks d.rules s =>
      Hist.Word.priority (rules := d.rules) (budget := d.budget) ⟨s, q⟩ j := by
  unfold Hist.Word.priority
  by_cases h : j ∈ s.1
  · simp only [h, dite_true]
    exact (measurable_pi_apply (⟨j, h⟩ : s.1)).comp measurable_fst
  · simp only [h, dite_false]
    exact measurable_const

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem measurableSet_valid : MeasurableSet {g : d.Word | Hist.Word.Valid g} := by
  refine MeasurableSpace.measurableSet_iInf.mpr fun s => ?_
  change MeasurableSet {q : (s.1 → ℝ) × Marks d.rules s |
    Hist.Word.Valid (rules := d.rules) (budget := d.budget) ⟨s, q⟩}
  have hpat : Measurable fun q : (s.1 → ℝ) × Marks d.rules s =>
      fun i => (q.2 i).isRight := by
    refine Measurable.of_eval fun i => ?_
    have h : Measurable (Sum.isRight :
        Unit ⊕ (d.rules (s.2.2 i).1).Mark → Bool) := by
      have he : (Sum.isRight : Unit ⊕ (d.rules (s.2.2 i).1).Mark → Bool) =
          Sum.elim (fun _ => false) (fun _ => true) := by
        funext u
        cases u <;> rfl
      rw [he]
      exact measurable_const.sumElim measurable_const
    exact h.comp ((measurable_pi_apply i).comp measurable_snd)
  have he : {q : (s.1 → ℝ) × Marks d.rules s |
      Hist.Word.Valid (rules := d.rules) (budget := d.budget) ⟨s, q⟩} =
      {q | (∀ j ∈ s.1, 0 ≤ Hist.Word.priority (rules := d.rules) (budget := d.budget) ⟨s, q⟩ j ∧
          Hist.Word.priority (rules := d.rules) (budget := d.budget) ⟨s, q⟩ j ≤ 1) ∧
        ∃ b : Fin s.2.1.val → Bool, (fun i => (q.2 i).isRight) = b ∧
          (∀ i : Fin s.2.1.val,
            (s.2.2 i).1 ∈ pendingOf d s b i.val ∧ b i = (s.2.2 i).2 ∧
            ∀ k ∈ pendingOf d s b i.val,
              Hist.Word.priority (rules := d.rules) (budget := d.budget) ⟨s, q⟩ (s.2.2 i).1 <
                Hist.Word.priority (rules := d.rules) (budget := d.budget) ⟨s, q⟩ k ∨
              (Hist.Word.priority (rules := d.rules) (budget := d.budget) ⟨s, q⟩ (s.2.2 i).1 =
                Hist.Word.priority (rules := d.rules) (budget := d.budget) ⟨s, q⟩ k ∧
                (s.2.2 i).1 ≤ k)) ∧
          pendingOf d s b s.2.1.val = ∅} := by
    ext q
    have hsome : ∀ i : Fin s.2.1.val, (q.2 i).getRight?.isSome = (q.2 i).isRight := by
      intro i
      cases q.2 i <;> rfl
    simp only [Set.mem_ofPred_eq, Hist.Word.Valid, pending_eq, exists_eq_left',
      Hist.Word.attempt, hsome]
  rw [he, measurableSet_setOfPred]
  have h01 : Measurable fun q : (s.1 → ℝ) × Marks d.rules s =>
      ∀ j ∈ s.1, 0 ≤ Hist.Word.priority (rules := d.rules) (budget := d.budget) ⟨s, q⟩ j ∧
        Hist.Word.priority (rules := d.rules) (budget := d.budget) ⟨s, q⟩ j ≤ 1 := by
    refine Measurable.forall fun j => Measurable.forall fun _ => ?_
    exact (measurableSet_setOfPred.mp (measurableSet_le measurable_const
      (measurable_priority d s j))).and (measurableSet_setOfPred.mp (measurableSet_le
      (measurable_priority d s j) measurable_const))
  refine h01.and (Measurable.exists fun b => ?_)
  refine (measurableSet_setOfPred.mp (hpat (measurableSet_singleton b))).and ?_
  refine Measurable.and (Measurable.forall fun i => ?_) measurable_const
  refine measurable_const.and (measurable_const.and
    (Measurable.forall fun k => Measurable.forall fun _ => ?_))
  have h1 := measurable_priority d s (s.2.2 i).1
  have h2 := measurable_priority d s k
  exact (measurableSet_setOfPred.mp (measurableSet_lt h1 h2)).or
    ((measurableSet_setOfPred.mp (measurableSet_eq_fun h1 h2)).and measurable_const)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem measurableSet_isHistory (cap : ℕ) :
    MeasurableSet {g : d.Word | Hist.Word.IsHistory cap g} := by
  have h := measurableSet_shape (rules := d.rules) (budget := d.budget) fun s =>
    connected d.rules s.failures ∧ s.1 = Hist.neighbourhood d.rules s.failures ∧ s.count ≤ cap
  exact (measurableSet_valid d).inter h

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem measurableSet_tieFree : MeasurableSet {g : d.Word | d.tieFree g} := by
  refine MeasurableSpace.measurableSet_iInf.mpr fun s => ?_
  change MeasurableSet {q : (s.1 → ℝ) × Marks d.rules s | ∀ j ∈ s.1, ∀ k ∈ s.1, j ≠ k →
    Hist.Word.priority (rules := d.rules) (budget := d.budget) ⟨s, q⟩ j ≠
      Hist.Word.priority (rules := d.rules) (budget := d.budget) ⟨s, q⟩ k}
  rw [measurableSet_setOfPred]
  refine Measurable.forall fun j => Measurable.forall fun _ => Measurable.forall fun k =>
    Measurable.forall fun _ => Measurable.forall fun _ => ?_
  exact (measurableSet_setOfPred.mp (measurableSet_eq_fun (measurable_priority d s j)
    (measurable_priority d s k))).not

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem measurableSet_validCollection (cap : ℕ) :
    MeasurableSet {γ : d.Collection | Hist.Collection.Valid cap γ} := by
  have h1 : MeasurableSet {γ : d.Collection | ∀ j g, γ j = Sum.inr g →
      g ∈ {g : d.Word | Hist.Word.IsHistory cap g ∧
        (j ∈ g.1.failures ∧ ∀ k ∈ g.1.failures, j ≤ k)}} :=
    measurableSet_slots (rules := d.rules) (budget := d.budget) _ fun j =>
      (measurableSet_isHistory d cap).inter (measurableSet_shape
        (rules := d.rules) (budget := d.budget) fun s => j ∈ s.failures ∧ ∀ k ∈ s.failures, j ≤ k)
  have hslot : ∀ (j : J) (S : Finset J), MeasurableSet
      {γ : d.Collection | γ j ∈ Sum.inr '' {g : d.Word | g.1.1 = S}} := by
    intro j S
    have hm : MeasurableSet {g : d.Word | g.1.1 = S} :=
      measurableSet_shape (rules := d.rules) (budget := d.budget) fun s => s.1 = S
    exact measurable_pi_apply (X := fun _ : J => Unit ⊕ d.Word) j hm.inr_image
  have h2 : MeasurableSet {γ : d.Collection | ∀ j k : J, j ≠ k → ∀ S T : Finset J,
      γ j ∈ Sum.inr '' {g : d.Word | g.1.1 = S} →
      γ k ∈ Sum.inr '' {g : d.Word | g.1.1 = T} → Disjoint S T} := by
    rw [measurableSet_setOfPred]
    refine Measurable.forall fun j => Measurable.forall fun k => Measurable.forall fun _ =>
      Measurable.forall fun S => Measurable.forall fun T => ?_
    exact (measurableSet_setOfPred.mp (hslot j S)).imp
      ((measurableSet_setOfPred.mp (hslot k T)).imp measurable_const)
  have he : {γ : d.Collection | Hist.Collection.Valid cap γ} =
      {γ : d.Collection | ∀ j g, γ j = Sum.inr g →
        g ∈ {g : d.Word | Hist.Word.IsHistory cap g ∧
          (j ∈ g.1.failures ∧ ∀ k ∈ g.1.failures, j ≤ k)}} ∩
      {γ : d.Collection | ∀ j k : J, j ≠ k → ∀ S T : Finset J,
        γ j ∈ Sum.inr '' {g : d.Word | g.1.1 = S} →
        γ k ∈ Sum.inr '' {g : d.Word | g.1.1 = T} → Disjoint S T} := by
    ext γ
    refine and_congr_right fun _ => ⟨fun h j k hjk S T => ?_, fun h j k g g' hjk hg hg' => ?_⟩
    · rintro ⟨g, hg, hgj⟩ ⟨g', hg', hgk⟩
      rw [← (hg : g.1.1 = S), ← (hg' : g'.1.1 = T)]
      exact h j k g g' hjk hgj.symm hgk.symm
    · exact h j k hjk _ _ ⟨g, rfl, hg.symm⟩ ⟨g', rfl, hg'.symm⟩
  rw [he]
  exact h1.inter h2

omit [NeZero R] [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem measurableSet_retained (B : Finset (Site R R)) (cap : ℕ) :
    MeasurableSet (retainedCollections d B cap) := by
  have hw : MeasurableSet (retainedWords d B cap) :=
    (measurableSet_isHistory d cap).inter ((measurableSet_shape
      (rules := d.rules) (budget := d.budget) fun s =>
        (s.1.biUnion fun j => (d.rules j).patch) ⊆ B).inter (measurableSet_tieFree d))
  have h2 : MeasurableSet
      {γ : d.Collection | ∀ g ∈ memberList γ, g ∈ retainedWords d B cap} := by
    have he : {γ : d.Collection | ∀ g ∈ memberList γ, g ∈ retainedWords d B cap} =
        {γ : d.Collection | ∀ j g, γ j = Sum.inr g → g ∈ retainedWords d B cap} := by
      ext γ
      simp only [Set.mem_ofPred_eq, mem_memberList]
      exact ⟨fun h j g hj => h g ⟨j, hj⟩, fun h g ⟨j, hj⟩ => h j g hj⟩
    rw [he]
    exact measurableSet_slots (rules := d.rules) (budget := d.budget) _ fun _ => hw
  exact (measurableSet_validCollection d cap).inter h2

omit [DecidableEq X] [DecidableEq Y] in
/-- Ties between priorities are null. -/
theorem ae_tieFree {C : ℝ} {P : ℕ} {c₀ cPath : ℝ} (hp : RuleProperties d C P c₀ cPath) :
    ∀ᵐ γ ∂ref d, ∀ g ∈ memberList γ, d.tieFree g := by
  have hprob : ∀ j, IsProbabilityMeasure (d.rules j).reference := fun j => (hp.normalized j).1
  have hmark : ∀ (s : Shape J d.budget) (i : Fin s.2.1.val),
      IsFiniteMeasure (markReference (rules := d.rules) s i) := by
    intro s i
    unfold markReference
    split <;> infer_instance
  have hprio : IsFiniteMeasure priorityReference := by
    unfold priorityReference
    exact isFiniteMeasure_restrict.mpr (by simp)
  have hfin : IsFiniteMeasure (wordReference (rules := d.rules) (budget := d.budget)) := by
    rw [wordReference, Measure.sum_fintype]
    refine ⟨?_⟩
    rw [Measure.finsetSum_apply]
    exact ENNReal.sum_lt_top.mpr fun s _ => measure_lt_top _ _
  have hword : ∀ᵐ g ∂wordReference (rules := d.rules) (budget := d.budget), d.tieFree g := by
    rw [wordReference, Measure.ae_sum_iff]
    intro s
    have hmk : Measurable (Sigma.mk (β := fun s : Shape J d.budget =>
        (s.1 → ℝ) × Marks d.rules s) s) :=
      fun S hS => MeasurableSpace.measurableSet_iInf.mp hS s
    rw [ae_map_iff hmk.aemeasurable (measurableSet_tieFree d)]
    have ht : ∀ᵐ t ∂Measure.pi (fun _ : s.1 => priorityReference),
        ∀ j k : s.1, j ≠ k → t j ≠ t k := by
      refine ae_all_iff.mpr fun j => ae_all_iff.mpr fun k => ?_
      by_cases hjk : j = k
      · exact Filter.Eventually.of_forall fun _ h => (h hjk).elim
      have hle : Measure.pi (fun _ : s.1 => priorityReference) ≤ volume := by
        unfold priorityReference
        rw [← Measure.restrict_pi_pi, ← volume_pi]
        exact Measure.restrict_le_self
      let φ : (s.1 → ℝ) →ₗ[ℝ] ℝ :=
        LinearMap.proj (R := ℝ) (φ := fun _ : s.1 => ℝ) j -
          LinearMap.proj (R := ℝ) (φ := fun _ : s.1 => ℝ) k
      have hφ : LinearMap.ker φ ≠ ⊤ := by
        intro h
        have h1 : Pi.single j (1 : ℝ) ∈ LinearMap.ker φ := h ▸ Submodule.mem_top
        simp [φ, Ne.symm hjk] at h1
      have h0 := Measure.addHaar_submodule (volume : Measure (s.1 → ℝ)) _ hφ
      have h1 : ∀ᵐ t ∂(volume : Measure (s.1 → ℝ)), t ∉ (LinearMap.ker φ : Set (s.1 → ℝ)) :=
        measure_eq_zero_iff_ae_notMem.mp h0
      refine Filter.Eventually.filter_mono (ae_mono hle) (h1.mono fun t ht _ h => ht ?_)
      simp [φ, h]
    have := fun i => hmark s i
    refine ((Measure.quasiMeasurePreserving_fst (μ := Measure.pi (fun _ : s.1 =>
      priorityReference)) (ν := Measure.pi (markReference (rules := d.rules) s))).ae ht).mono
      fun q hq j hj k hk hjk => ?_
    have h := hq ⟨j, hj⟩ ⟨k, hk⟩ fun h => hjk (congrArg Subtype.val h)
    simpa only [Hist.Word.priority, hj, hk, dite_true] using h
  let μ : J → Measure (Unit ⊕ d.Word) := fun j => Measure.dirac (Sum.inl ()) +
    ((historyReference (rules := d.rules) (budget := d.budget) d.cap).restrict
      {g | j ∈ g.1.failures ∧ ∀ k ∈ g.1.failures, j ≤ k}).map Sum.inr
  have hslot : ∀ j : J, ∀ᵐ u ∂μ j, ∀ g, u = Sum.inr g → d.tieFree g := by
    intro j
    have hm : MeasurableSet {u : Unit ⊕ d.Word | ∀ g, u = Sum.inr g → d.tieFree g} := by
      have he : {u : Unit ⊕ d.Word | ∀ g, u = Sum.inr g → d.tieFree g} =
          (Sum.inr '' {g : d.Word | d.tieFree g}ᶜ)ᶜ := by
        ext u
        simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_image, not_exists, not_and]
        refine ⟨fun h g hg e => hg (h g e.symm), fun h g e => ?_⟩
        by_contra hg
        exact h g hg e.symm
      rw [he]
      exact (measurableSet_tieFree d).compl.inr_image.compl
    refine ae_add_measure_iff.mpr ⟨?_, ?_⟩
    · rw [ae_iff]
      have h1 : (Sum.inl () : Unit ⊕ d.Word) ∈
          {u : Unit ⊕ d.Word | ∀ g, u = Sum.inr g → d.tieFree g} :=
        fun g h => (Sum.inl_ne_inr h).elim
      change Measure.dirac (Sum.inl ()) {u : Unit ⊕ d.Word |
        ∀ g, u = Sum.inr g → d.tieFree g}ᶜ = 0
      rw [Measure.dirac_apply' _ hm.compl]
      exact Set.indicator_of_notMem (not_not_intro h1) _
    · rw [ae_map_iff measurable_inr.aemeasurable hm]
      have h1 : ∀ᵐ g ∂(historyReference (rules := d.rules) (budget := d.budget) d.cap).restrict
          {g | j ∈ g.1.failures ∧ ∀ k ∈ g.1.failures, j ≤ k}, d.tieFree g :=
        ae_restrict_of_ae (ae_restrict_of_ae hword)
      exact h1.mono fun g hg g' h => Sum.inr_injective h ▸ hg
  have hall : ∀ᵐ γ ∂ref d, ∀ j g, γ j = Sum.inr g → d.tieFree g := by
    refine ae_restrict_of_ae (ae_all_iff.mpr fun j => ?_)
    have : ∀ i, IsFiniteMeasure (μ i) := fun i => by
      unfold μ historyReference
      infer_instance
    exact (Measure.tendsto_eval_ae_ae (μ := μ) (i := j)).eventually (hslot j)
  refine hall.mono fun γ h g hg => ?_
  obtain ⟨j, hj⟩ := mem_memberList.mp hg
  exact h j g hj

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem failures_subset {cap : ℕ} {g : d.Word} (hg : Hist.Word.IsHistory cap g) :
    g.1.failures.Nonempty ∧ g.1.failures ⊆ g.1.1 := by
  refine ⟨hg.2.1.1, fun j hj => ?_⟩
  rw [hg.2.2.1]
  exact Finset.mem_biUnion.mpr ⟨j, hj, by
    classical
    exact Finset.mem_insert_self _ _⟩

omit [DecidableEq X] [DecidableEq Y] in
theorem sites_nonempty {C : ℝ} {P : ℕ} {c₀ cPath : ℝ} (hp : RuleProperties d C P c₀ cPath)
    {cap : ℕ} {g : d.Word} (hg : Hist.Word.IsHistory cap g) : g.sites.Nonempty := by
  obtain ⟨⟨j, hj⟩, hsub⟩ := failures_subset d hg
  obtain ⟨x, hx⟩ := (hp.moving j).1
  exact ⟨x, Finset.mem_biUnion.mpr ⟨j, hsub hj, (hp.locality j).1 hx⟩⟩

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem memberList_nodup {cap : ℕ} {γ : d.Collection} (hγ : Hist.Collection.Valid cap γ) :
    (memberList γ).Nodup := by
  refine List.Nodup.filterMap (fun j k g hj hk => ?_) (Finset.sort_nodup _ _)
  have hj' : γ j = Sum.inr g := Sum.getRight?_eq_some_iff.mp hj
  have hk' : γ k = Sum.inr g := Sum.getRight?_eq_some_iff.mp hk
  by_contra hjk
  have h : Disjoint g.1.1 g.1.1 := hγ.2 j k g g hjk hj' hk'
  obtain ⟨⟨i, hi⟩, hsub⟩ := failures_subset d (hγ.1 j g hj').1
  exact Finset.disjoint_left.mp h (hsub hi) (hsub hi)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem label_mem {g : d.Word} (hg : Hist.Word.Valid g) {a : Attempt d.rules}
    (ha : a ∈ Hist.Word.attempts g) : a.1 ∈ g.1.1 := by
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
  have hsub : ∀ (L : List (J × Bool)) (A : Finset J), A ⊆ g.1.1 →
      L.foldl (fun A a =>
        if a.2 then A ∪ (neighbours d.rules a.1 ∩ g.1.1) else A.erase a.1) A ⊆ g.1.1 := by
    intro L
    induction L with
    | nil => exact fun A h => h
    | cons a L ih =>
      intro A h
      refine ih _ ?_
      dsimp only
      split
      · exact Finset.union_subset h Finset.inter_subset_right
      · exact (Finset.erase_subset _ _).trans h
  have h := (hg.2.1 i).1
  rw [pending_eq] at h
  exact hsub _ _ subset_rfl h

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
/-- Undoing a collection changes spins on the sites of its members only. -/
theorem agree_undo (hloc : ∀ j, (d.rules j).Local) {cap : ℕ} {γ : d.Collection}
    (hγ : Hist.Collection.Valid cap γ) (r : State X Y n) (z : X ⊕ Y)
    (hz : ∀ g ∈ memberList γ, d.blockOf z ∉ g.sites) :
    joinState r z = joinState (Hist.Collection.undo γ r) z := by
  have hstep : ∀ (a : Attempt d.rules) (w : State X Y n), d.blockOf z ∉ (d.rules a.1).patch →
      joinState ((attemptMap a).symm w) z = joinState w z := by
    rintro ⟨j, _ | mark⟩ w h
    · rfl
    have hm : d.blockOf z ∉ (d.rules j).moving := fun hc => h ((hloc j).1 hc)
    change joinState (((d.rules j).map mark).symm w) z = joinState w z
    have happ := ((d.rules j).map mark).apply_symm_apply w
    generalize ((d.rules j).map mark).symm w = u at happ
    subst happ
    cases z with
    | inl x => exact ((hloc j).2.1 u mark x hm).symm
    | inr y => exact ((hloc j).2.2.1 u mark y hm).symm
  have hword : ∀ (L : List (Attempt d.rules)) (w : State X Y n),
      (∀ a ∈ L, d.blockOf z ∉ (d.rules a.1).patch) →
      joinState (L.foldl (fun w a => (attemptMap a).symm w) w) z = joinState w z := by
    intro L
    induction L with
    | nil => exact fun _ _ => rfl
    | cons a L ih =>
      intro w h
      rw [List.foldl_cons, ih _ fun b hb => h b (List.mem_cons_of_mem _ hb),
        hstep a w (h a List.mem_cons_self)]
  have hcoll : ∀ (L : List d.Word) (w : State X Y n),
      (∀ g ∈ L, Hist.Word.Valid g ∧ d.blockOf z ∉ g.sites) →
      joinState (L.foldl (fun w g => Hist.Word.undo g w) w) z = joinState w z := by
    intro L
    induction L with
    | nil => exact fun _ _ => rfl
    | cons g L ih =>
      intro w h
      rw [List.foldl_cons, ih _ fun b hb => h b (List.mem_cons_of_mem _ hb)]
      obtain ⟨hv, hg⟩ := h g List.mem_cons_self
      refine hword _ _ fun a ha hc => hg (Finset.mem_biUnion.mpr ⟨a.1, ?_, hc⟩)
      exact label_mem d hv (List.mem_reverse.mp ha)
  refine (hcoll _ r fun g hg => ⟨?_, hz g hg⟩).symm
  obtain ⟨j, hj⟩ := mem_memberList.mp hg
  exact (hγ.1 j g hj).1.1

end

end SigmaModel.HistoryMatchedIncrement
