module

public import SigmaModel.Proofs.Hist.Symmetry.WordMeasure
public import SigmaModel.Proofs.Hist.Symmetry.Reindex

/-! # HistorySymmetry: the reference on compatible collections (P2:L1783–1785, L1864). -/

@[expose] public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist
open scoped ENNReal

namespace SigmaModel.HistorySymmetry

noncomputable section

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  {d : StepData X Y (Site R R) J n} (s : StepSymmetry d)

abbrev Slot (d : StepData X Y (Site R R) J n) := Unit ⊕ d.Word

def anchor (u : Slot d) : Option J :=
  open Classical in
  match u with
  | Sum.inl _ => none
  | Sum.inr g => if h : g.1.failures.Nonempty then some (g.1.failures.min' h) else none

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [NeZero R] in
theorem anchor_eq_some (g : d.Word) (j : J) :
    anchor (Sum.inr g) = some j ↔ j ∈ g.1.failures ∧ ∀ k ∈ g.1.failures, j ≤ k := by
  classical
  change (if h : g.1.failures.Nonempty then some (g.1.failures.min' h) else none) = some j ↔ _
  by_cases h : g.1.failures.Nonempty
  · rw [dite_eq_left h]
    constructor
    · intro hj
      have he := Option.some.inj hj
      subst j
      exact ⟨Finset.min'_mem _ _, fun k hk => Finset.min'_le _ _ hk⟩
    · rintro ⟨hj, hmin⟩
      exact congrArg some (le_antisymm (Finset.min'_le _ _ hj) (hmin _ (Finset.min'_mem _ _)))
  · rw [dite_eq_right h]
    simp only [reduceCtorEq, false_iff]
    exact fun h' => h ⟨j, h'.1⟩

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [NeZero R] in
theorem measurable_anchor (j : J) : MeasurableSet {u : Slot d | anchor u = some j} := by
  apply Measurable.setOf
  apply measurable_fun_sum
  · change Measurable (fun _ : Unit => (none : Option J) = some j)
    exact measurable_const
  · apply measurable_from_sigma
    intro t
    change Measurable (fun _ : WordFibre d t =>
      (if h : t.failures.Nonempty then some (t.failures.min' h) else none) = some j)
    exact measurable_const

def slotEquiv : Slot d ≃ᵐ Slot d :=
  (MeasurableEquiv.refl Unit).sumCongr (wordEquiv s)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] [NeZero R] in
@[simp] theorem slotEquiv_inr (g : d.Word) : slotEquiv s (Sum.inr g) = Sum.inr (wordEquiv s g) :=
  rfl

def relabelCollection (γ : d.Collection) : d.Collection :=
  scatter (anchor ∘ (slotEquiv s).symm) anchor (fun j => slotEquiv s (γ j))

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] [NeZero R] in
theorem compatible_relabel (g h : d.Word) :
    (wordEquiv s g).compatible (wordEquiv s h) ↔ g.compatible h := by
  simp only [Word.compatible, wordEquiv_shape, shapeEquiv_initial, Finset.disjoint_map]

def Ready (γ : d.Collection) : Prop :=
  (∀ j g, γ j = Sum.inr g → g.IsHistory d.cap) ∧
    ∀ j k g h, j ≠ k → γ j = Sum.inr g → γ k = Sum.inr h → g.compatible h

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
private theorem measurable_history_slot :
    Measurable (fun u : Slot d => ∀ g, u = Sum.inr g → g.IsHistory d.cap) := by
  let F : Slot d → Prop := Sum.elim (fun _ => True) (fun g => g.IsHistory d.cap)
  have h : Measurable F := by
    apply measurable_fun_sum
    · change Measurable (fun _ : Unit => True)
      exact measurable_const
    · change Measurable (fun g : d.Word => g.IsHistory d.cap)
      exact (HistoryNormalisation.measurableSet_isHistory d.cap).mem
  have he (u : Slot d) : (∀ g, u = Sum.inr g → g.IsHistory d.cap) = F u := by
    cases u with
    | inl x =>
      exact propext ⟨fun _ => trivial, fun _ _ he => (Sum.inl_ne_inr he).elim⟩
    | inr g =>
      exact propext ⟨fun h => h _ rfl, fun h g' he => (Sum.inr.inj he) ▸ h⟩
  simpa only [he] using h

private def slotInitial (u : Slot d) : Finset J :=
  u.elim (fun _ => ∅) (fun g => g.1.1)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] [NeZero R] in
private theorem measurable_slotInitial (i : J) :
    Measurable (fun u : Slot d => i ∈ slotInitial u) := by
  apply measurable_fun_sum
  · change Measurable (fun _ : Unit => i ∈ (∅ : Finset J))
    exact measurable_const
  · apply measurable_from_sigma
    intro t
    change Measurable (fun _ : WordFibre d t => i ∈ t.1)
    exact measurable_const

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] [NeZero R] in
private theorem slotCompatible_iff (u v : Slot d) :
    (∀ g h, u = Sum.inr g → v = Sum.inr h → g.compatible h) ↔
      (∀ i ∈ slotInitial u, i ∉ slotInitial v) := by
  cases u with
  | inl x =>
    exact ⟨fun _ _ hi => (Finset.notMem_empty _ hi).elim,
      fun _ _ _ he => (Sum.inl_ne_inr he).elim⟩
  | inr g =>
    cases v with
    | inl x =>
      exact ⟨fun _ i _ => Finset.notMem_empty i, fun _ _ _ _ he => (Sum.inl_ne_inr he).elim⟩
    | inr h =>
      exact ⟨fun hv => Finset.disjoint_left.mp (hv _ _ rfl rfl),
        fun hd _ _ hg hh => (Sum.inr.inj hg) ▸ (Sum.inr.inj hh) ▸ Finset.disjoint_left.mpr hd⟩

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
private theorem measurable_ready : MeasurableSet {γ : d.Collection | Ready γ} := by
  have hc (j k : J) : Measurable
      (fun γ : d.Collection => ∀ g h, γ j = Sum.inr g → γ k = Sum.inr h → g.compatible h) := by
    simp_rw [slotCompatible_iff]
    exact Measurable.forall fun i => ((measurable_slotInitial i).comp (measurable_pi_apply j)).imp
      (((measurable_slotInitial i).comp (measurable_pi_apply k)).not)
  have he (γ : d.Collection) :
      (∀ j k g h, j ≠ k → γ j = Sum.inr g → γ k = Sum.inr h → g.compatible h) ↔
        ∀ j k, j ≠ k → ∀ g h, γ j = Sum.inr g → γ k = Sum.inr h → g.compatible h :=
    ⟨fun h j k hne g h' => h j k g h' hne, fun h j k g h' hne => h j k hne g h'⟩
  simp only [Ready, he]
  exact ((Measurable.forall fun j => measurable_history_slot.comp (measurable_pi_apply j)).and
    (Measurable.forall fun j => Measurable.forall fun k =>
      (show Measurable (fun _ : d.Collection => j ≠ k) from measurable_const).imp (hc j k))).setOf

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem valid_iff_ready (γ : d.Collection) :
    Collection.Valid d.cap γ ↔ Ready γ ∧ UsesAddress anchor γ := by
  have h (j : J) (hv : ∀ g, γ j = Sum.inr g → g.IsHistory d.cap) :
      (∀ g, γ j = Sum.inr g → j ∈ g.1.failures ∧
        ∀ k ∈ g.1.failures, j ≤ k) ↔ (∀ k, anchor (γ j) = some k → j = k) := by
    cases hj : γ j with
    | inl u => simp [anchor]
    | inr g =>
      simp only [Sum.inr.injEq, forall_eq', ← anchor_eq_some]
      constructor
      · exact fun h k hk => Option.some.inj (h.symm.trans hk)
      · intro h
        have hg := (hv g hj).2.1.1
        have ha : anchor (Sum.inr g) = some (g.1.failures.min' hg) := by
          simp [anchor, hg]
        rw [h _ ha]
        exact ha
  constructor
  · intro hv
    exact ⟨⟨fun j g hg => (hv.1 j g hg).1, hv.2⟩,
      fun j => (h j (fun g hg => (hv.1 j g hg).1)).mp (fun g hg => (hv.1 j g hg).2)⟩
  · rintro ⟨⟨hv, hc⟩, ha⟩
    exact ⟨fun j g hg => ⟨hv j g hg, (h j (hv j)).mpr (ha j) g hg⟩, hc⟩

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
private theorem ready_reindex (γ : d.Collection) (e : Equiv.Perm J) :
    Ready (γ ∘ e.symm) ↔ Ready γ := by
  constructor
  · intro h
    refine ⟨fun j g hj => h.1 (e j) g (by simpa), ?_⟩
    intro j k g h' hjk hj hk
    exact h.2 (e j) (e k) g h' (fun he => hjk (e.injective he)) (by simpa) (by simpa)
  · intro h
    exact ⟨fun j g hj => h.1 _ g hj,
      fun j k g h' hjk hj hk => h.2 _ _ g h' (fun he => hjk (e.symm.injective he)) hj hk⟩

def slotReference (d : StepData X Y (Site R R) J n) : Measure (Slot d) :=
  Measure.dirac (Sum.inl ()) +
    (historyReference (rules := d.rules) (budget := d.budget) d.cap).map Sum.inr

def rawCollectionReference (d : StepData X Y (Site R R) J n) : Measure d.Collection :=
  Measure.pi fun _ : J => slotReference d

omit [DecidableEq X] [DecidableEq Y] in
private theorem slotReference_finite {C c₀ cPath : ℝ} {P : ℕ}
    (hp : RuleProperties d C P c₀ cPath) : IsFiniteMeasure (slotReference d) := by
  have := wordReference_finite hp
  unfold slotReference historyReference
  infer_instance

omit [DecidableEq X] [DecidableEq Y] in
private theorem slot_reference_preserving {C c₀ cPath : ℝ} {P : ℕ}
    (hp : RuleProperties d C P c₀ cPath) (hs : s.Valid d) :
    MeasurePreserving (slotEquiv s) (slotReference d) (slotReference d) := by
  refine ⟨(slotEquiv s).measurable, ?_⟩
  unfold slotReference
  rw [Measure.map_add _ _ (slotEquiv s).measurable, Measure.map_dirac' (slotEquiv s).measurable,
    Measure.map_map (slotEquiv s).measurable measurable_inr,
    show slotEquiv s ∘ Sum.inr = Sum.inr ∘ wordEquiv s from rfl,
    ← Measure.map_map measurable_inr (wordEquiv s).measurable,
    (historyReference_preserving s hp hs).map_eq]
  rfl

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem collectionReference_eq_restrict
    (hfin : IsFiniteMeasure (slotReference d)) :
    collectionReference (rules := d.rules) (budget := d.budget) d.cap =
      (rawCollectionReference d).restrict {γ | Collection.Valid d.cap γ} := by
  let U (j : J) : Set (Slot d) := {u | ∀ k, anchor u = some k → j = k}
  have hU (j : J) : MeasurableSet (U j) :=
    (Measurable.forall fun k => (measurable_anchor k).mem.imp measurable_const).setOf
  have he (j : J) :
      (slotReference d).restrict (U j) =
        Measure.dirac (Sum.inl ()) +
          ((historyReference (rules := d.rules) (budget := d.budget) d.cap).restrict
            {g | j ∈ g.1.failures ∧ ∀ k ∈ g.1.failures, j ≤ k}).map Sum.inr := by
    classical
    have hmem : (Sum.inl () : Slot d) ∈ U j := by simp [U, anchor]
    rw [slotReference, Measure.restrict_add, restrict_dirac' (hU j), ite_eq_left hmem]
    congr 1
    rw [Measure.restrict_map measurable_inr (hU j)]
    -- This identity only needs to hold on the history reference.
    congr 1
    apply Measure.restrict_congr_set
    filter_upwards [ae_restrict_mem
      (HistoryNormalisation.measurableSet_isHistory (rules := d.rules) (budget := d.budget)
        d.cap)] with g hg
    change (∀ k, anchor (Sum.inr g) = some k → j = k) =
      (j ∈ g.1.failures ∧ ∀ k ∈ g.1.failures, j ≤ k)
    apply propext
    rw [← anchor_eq_some g j]
    have hn : g.1.failures.Nonempty := hg.2.1.1
    simp [anchor, hn, eq_comm]
  unfold collectionReference rawCollectionReference
  simp_rw [← he]
  rw [← Measure.restrict_pi_pi, Measure.restrict_restrict
    (HistoryNormalisation.measurableSet_collectionValid d.cap)]
  congr 1
  ext γ
  constructor
  · exact fun h => h.1
  · intro h
    exact ⟨h, fun j _ => ((valid_iff_ready γ).mp h).2 j⟩

omit [DecidableEq X] [DecidableEq Y] in
private theorem ae_injective_slots {C c₀ cPath : ℝ} {P : ℕ}
    (hp : RuleProperties d C P c₀ cPath) :
    ∀ᵐ γ ∂rawCollectionReference d, ∀ j g, γ j = Sum.inr g → Function.Injective g.2.1 := by
  have := slotReference_finite hp
  have hfibre : ∀ᵐ u : Slot d ∂slotReference d,
      ∀ g : d.Word, u = Sum.inr g → Function.Injective g.2.1 := by
    unfold slotReference
    rw [ae_add_measure_iff]
    constructor
    · have h : ∀ᵐ u : Slot d ∂Measure.dirac (Sum.inl ()),
          u ∈ Set.range (Sum.inl : Unit → Slot d) :=
        (mem_ae_dirac_iff measurableSet_range_inl).mpr ⟨(), rfl⟩
      filter_upwards [h] with u hu
      obtain ⟨u, rfl⟩ := hu
      exact fun g h => (Sum.inl_ne_inr h).elim
    · have hh : ∀ᵐ g : d.Word ∂historyReference d.cap, Function.Injective g.2.1 :=
        ae_restrict_of_ae (ae_wordReference_injective hp)
      have hinr : MeasurableEmbedding (Sum.inr : d.Word → Slot d) :=
        ⟨fun _ _ h => Sum.inr.inj h, measurable_inr, fun _ h => h.inr_image⟩
      apply hinr.ae_map_iff.mpr
      filter_upwards [hh] with g hg h hh
      exact Sum.inr.inj hh ▸ hg
  exact ae_all_iff.mpr fun j =>
    (Measure.tendsto_eval_ae_ae (μ := fun _ : J => slotReference d) (i := j)).eventually hfibre

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem anchor_some_initial {g : d.Word} (hg : g.IsHistory d.cap) {j : J}
    (hj : anchor (Sum.inr g) = some j) : j ∈ g.1.1 := by
  have hf := ((anchor_eq_some g j).mp hj).1
  rw [hg.2.2.1, Hist.neighbourhood, Finset.mem_biUnion]
  exact ⟨j, hf, by simp [neighbours]⟩

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
private theorem ready_anchor_injective {γ : d.Collection} (hγ : Ready γ) (i j k : J)
    (hi : anchor (γ i) = some k) (hj : anchor (γ j) = some k) : i = j := by
  cases hi' : γ i with
  | inl u => simp [hi', anchor] at hi
  | inr g =>
    cases hj' : γ j with
    | inl u => simp [hj', anchor] at hj
    | inr h =>
      rw [hi'] at hi
      rw [hj'] at hj
      exact not_ne_iff.mp fun hne => Finset.disjoint_left.mp (hγ.2 i j g h hne hi' hj')
        (anchor_some_initial (hγ.1 i g hi') hi) (anchor_some_initial (hγ.1 j h hj') hj)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] [NeZero R] in
private theorem slotEquiv_symm_inr (g : d.Word) :
    (slotEquiv s).symm (Sum.inr g) = Sum.inr ((wordEquiv s).symm g) := by
  apply (slotEquiv s).injective
  simp

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] [NeZero R] in
@[simp] theorem slotEquiv_inl (u : Unit) : slotEquiv s (Sum.inl u) = Sum.inl u := rfl

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] [NeZero R] in
@[simp] private theorem slotEquiv_symm_inl (u : Unit) :
    (slotEquiv s).symm (Sum.inl u) = Sum.inl u := by
  apply (slotEquiv s).injective
  simp

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
private theorem anchor_old_initial {g : d.Word} (hg : g.IsHistory d.cap) {j : J}
    (hj : anchor ((slotEquiv s).symm (Sum.inr g)) = some j) : s.label j ∈ g.1.1 := by
  rw [slotEquiv_symm_inr] at hj
  let h := (wordEquiv s).symm g
  have he : wordEquiv s h = g := (wordEquiv s).apply_symm_apply g
  have hj' := ((anchor_eq_some h j).mp hj).1
  have hjg : s.label j ∈ g.1.failures := by
    rw [← he, wordEquiv_shape, failures_relabel]
    exact Finset.mem_map.mpr ⟨j, hj', rfl⟩
  rw [hg.2.2.1, Hist.neighbourhood, Finset.mem_biUnion]
  exact ⟨_, hjg, by simp [neighbours]⟩

omit [DecidableEq X] [DecidableEq Y] in
private theorem scatter_history_preserving {C c₀ cPath : ℝ} {P : ℕ}
    (hp : RuleProperties d C P c₀ cPath) :
    MeasurePreserving (scatter (anchor ∘ (slotEquiv s).symm) anchor)
      ((rawCollectionReference d).restrict
        ({γ | Ready γ} ∩ {γ | UsesAddress (anchor ∘ (slotEquiv s).symm) γ}))
      (collectionReference d.cap) := by
  have := slotReference_finite hp
  rw [collectionReference_eq_restrict (slotReference_finite hp)]
  have hset : {γ : d.Collection | Collection.Valid d.cap γ} =
      {γ | Ready γ} ∩ {γ | UsesAddress anchor γ} := Set.ext valid_iff_ready
  rw [hset]
  apply scatter_preserving _ (fun j => (measurable_anchor j).preimage (slotEquiv s).symm.measurable)
    measurable_anchor measurable_ready ready_reindex
  · intro γ hγ j
    cases hj : γ j with
    | inl u => rfl
    | inr g =>
      have hg := (hγ.1 j g hj).2.1.1
      let h := (wordEquiv s).symm g
      have he : wordEquiv s h = g := (wordEquiv s).apply_symm_apply g
      have hn : h.1.failures.Nonempty := by
        rw [← he, wordEquiv_shape, failures_relabel, Finset.map_nonempty] at hg
        exact hg
      simp [slotEquiv_symm_inr, anchor, hg, hn, h]
  · intro γ hγ i j k hi hj
    cases hi' : γ i with
    | inl u => simp [hi', anchor] at hi
    | inr g =>
      cases hj' : γ j with
      | inl u => simp [hj', anchor] at hj
      | inr h =>
        exact not_ne_iff.mp fun hne => Finset.disjoint_left.mp (hγ.2 i j g h hne hi' hj')
          (anchor_old_initial s (hγ.1 i g hi') (by simpa only [Function.comp_apply, hi'] using hi))
          (anchor_old_initial s (hγ.1 j h hj') (by simpa only [Function.comp_apply, hj'] using hj))
  · exact fun γ hγ => ready_anchor_injective hγ

omit [DecidableEq X] [DecidableEq Y] in
theorem collectionReference_preserving {C c₀ cPath : ℝ} {P : ℕ}
    (hp : RuleProperties d C P c₀ cPath) (hs : s.Valid d) :
    MeasurePreserving (relabelCollection s) (collectionReference (rules := d.rules)
      (budget := d.budget) d.cap) (collectionReference d.cap) := by
  have := slotReference_finite hp
  let T : d.Collection → d.Collection := fun γ j => slotEquiv s (γ j)
  have hT : MeasurePreserving T (rawCollectionReference d) (rawCollectionReference d) :=
    measurePreserving_pi _ _ (fun _ => slot_reference_preserving s hp hs)
  let S := {γ : d.Collection | Ready γ} ∩ {γ | UsesAddress (anchor ∘ (slotEquiv s).symm) γ}
  have hS : MeasurableSet S := measurable_ready.inter
    ((Measurable.forall fun j : J => Measurable.forall fun k : J =>
      ((((measurable_anchor k).preimage (slotEquiv s).symm.measurable).preimage
        (measurable_pi_apply j)).mem.imp measurable_const)).setOf)
  have hpre : T ⁻¹' S =ᵐ[rawCollectionReference d] {γ | Collection.Valid d.cap γ} := by
    filter_upwards [ae_injective_slots hp] with γ hγ
    apply propext
    rw [valid_iff_ready]
    have ha : UsesAddress (anchor ∘ (slotEquiv s).symm) (T γ) ↔ UsesAddress anchor γ := by
      simp [UsesAddress, T]
    have hb : Ready (T γ) ↔ Ready γ := by
      have hm (j : J) (g : d.Word) : T γ j = Sum.inr g ↔
          γ j = Sum.inr ((wordEquiv s).symm g) := by
        change slotEquiv s (γ j) = _ ↔ _
        rw [← slotEquiv_symm_inr]
        exact ⟨fun h => by rw [← h, MeasurableEquiv.symm_apply_apply],
          fun h => by rw [h, MeasurableEquiv.apply_symm_apply]⟩
      constructor
      · intro h
        refine ⟨fun j g hg => (isHistory_relabel s hs g (hγ j g hg)).mp ?_, ?_⟩
        · exact h.1 j _ ((hm j _).mpr (by simpa))
        · intro i j g h' hij hg hh
          exact (compatible_relabel s g h').mp
            (h.2 i j _ _ hij ((hm i _).mpr (by simpa)) ((hm j _).mpr (by simpa)))
      · intro h
        refine ⟨fun j g hg => ?_, ?_⟩
        · have hg' := (hm j g).mp hg
          simpa only [MeasurableEquiv.apply_symm_apply] using
            (isHistory_relabel s hs _ (hγ j _ hg')).mpr (h.1 j _ hg')
        · intro i j g h' hij hg hh
          simpa only [MeasurableEquiv.apply_symm_apply] using (compatible_relabel s _ _).mpr
            (h.2 i j _ _ hij ((hm i _).mp hg) ((hm j _).mp hh))
    exact and_congr hb ha
  have hh := hT.restrict_preimage hS
  rw [Measure.restrict_congr_set hpre, ← collectionReference_eq_restrict
    (slotReference_finite hp)] at hh
  exact (scatter_history_preserving s hp).comp hh

end

end SigmaModel.HistorySymmetry


