module

public import SigmaModel.Proofs.Hist.JetInsertion.Measurable

/-!
# HistoryJetInsertion: the reinsertion formula for the history reference

The collection reference is a product over the slots, restricted to valid collections. Deleting
the words in a fixed injective list of slots and reinserting them gives independent history
reference variables (P2:L1787–1800, L2213–2227).
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist
open scoped ENNReal

namespace SigmaModel.HistoryJetInsertion

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  {d : StepData X Y (Site R R) J n}

/-- The words whose slot is `j`. -/
@[expose] def slotSet (d : StepData X Y (Site R R) J n) (j : J) : Set d.Word :=
  {g | j ∈ g.1.failures ∧ ∀ k ∈ g.1.failures, j ≤ k}

/-- The reference of one slot. -/
@[expose] noncomputable def slotReference (d : StepData X Y (Site R R) J n) (j : J) :
    Measure (Unit ⊕ d.Word) :=
  Measure.dirac (Sum.inl ()) +
    ((historyReference (rules := d.rules) (budget := d.budget) d.cap).restrict
      (slotSet d j)).map Sum.inr

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem collectionReference_eq :
    collectionReference (rules := d.rules) (budget := d.budget) d.cap =
      (Measure.pi (slotReference d)).restrict {γ | Collection.Valid d.cap γ} := rfl

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] [Fintype J] in
theorem measurableSet_slotSet (j : J) : MeasurableSet (slotSet d j) :=
  measurableSet_word_shape fun s => j ∈ s.failures ∧ ∀ k ∈ s.failures, j ≤ k

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] [Fintype J]
  [LinearOrder J] in
theorem measurableSet_isLeft :
    MeasurableSet (Set.range (Sum.inl : Unit → Unit ⊕ d.Word)) :=
  measurableSet_range_inl

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
/-- A valid collection stays valid when slots are emptied. -/
theorem valid_of_valid_extend {ι : Type*} {s : ι → J}
    {x : ι → d.Word} {η : d.Collection} (hη : ∀ i, η (s i) = Sum.inl ())
    (h : Collection.Valid d.cap (Function.extend s (Sum.inr ∘ x) η)) :
    Collection.Valid d.cap η := by
  classical
  have key : ∀ j g, η j = Sum.inr g → Function.extend s (Sum.inr ∘ x) η j = Sum.inr g := by
    intro j g hj
    have : ¬∃ i, s i = j := by
      rintro ⟨i, rfl⟩
      rw [hη i] at hj
      exact Sum.inl_ne_inr hj
    rw [Function.extend_apply' _ _ _ this]
    exact hj
  exact ⟨fun j g hj => h.1 j g (key j g hj),
    fun j k g g' hjk hj hk => h.2 j k g g' hjk (key j g hj) (key k g' hk)⟩

section Marginal

variable [IsFiniteMeasure (historyReference (rules := d.rules) (budget := d.budget) d.cap)]

instance isFiniteMeasure_slotReference (j : J) : IsFiniteMeasure (slotReference d j) := by
  unfold slotReference
  infer_instance

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R]
  [IsFiniteMeasure (historyReference (rules := d.rules) (budget := d.budget) d.cap)] in
private theorem slotReference_isLeft (j : J) :
    slotReference d j (Set.range Sum.inl) = 1 := by
  unfold slotReference
  have h1 : (Sum.inr : d.Word → Unit ⊕ d.Word) ⁻¹' Set.range Sum.inl = ∅ := by
    ext g
    simp
  rw [Measure.add_apply, Measure.map_apply measurable_inr measurableSet_isLeft, h1,
    measure_empty, add_zero, Measure.dirac_apply' _ measurableSet_isLeft]
  simp

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R]
  [IsFiniteMeasure (historyReference (rules := d.rules) (budget := d.budget) d.cap)] in
private theorem slotReference_isRight (j : J) :
    (slotReference d j).restrict (Set.range Sum.inr) =
      ((historyReference (rules := d.rules) (budget := d.budget) d.cap).restrict
        (slotSet d j)).map Sum.inr := by
  unfold slotReference
  have h0 : (Measure.dirac (Sum.inl () : Unit ⊕ d.Word)).restrict (Set.range Sum.inr) = 0 := by
    rw [Measure.restrict_eq_zero, Measure.dirac_apply' _ measurableSet_range_inr]
    simp
  rw [Measure.restrict_add, h0, zero_add, Measure.restrict_eq_self_of_ae_mem]
  refine (ae_map_iff measurable_inr.aemeasurable measurableSet_range_inr).mpr ?_
  exact ae_of_all _ fun g => ⟨g, rfl⟩

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
/-- Reinsertion at fixed slots, before the restriction to valid collections. -/
private theorem lintegral_reinsert_pi {ι : Type*} [Fintype ι] (s : ι ↪ J)
    (f : d.Collection → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ γ, {γ : d.Collection | ∀ i, γ (s i) ∈ Set.range Sum.inr}.indicator f γ
        ∂Measure.pi (slotReference d)) =
      ∫⁻ η, {η : d.Collection | ∀ i, η (s i) ∈ Set.range Sum.inl}.indicator
        (fun η => ∫⁻ x, f (Function.extend s (Sum.inr ∘ x) η)
          ∂Measure.pi fun i => (historyReference (rules := d.rules) (budget := d.budget)
            d.cap).restrict (slotSet d (s i))) η ∂Measure.pi (slotReference d) := by
  classical
  set hist := historyReference (rules := d.rules) (budget := d.budget) d.cap with hhist
  set S : Finset J := Finset.univ.map s with hS
  have hmemS : ∀ i, s i ∈ S := fun i => Finset.mem_map_of_mem _ (Finset.mem_univ _)
  let e : ι ≃ S := Equiv.ofBijective (fun i => ⟨s i, hmemS i⟩)
    ⟨fun i k h => s.injective (congrArg Subtype.val h), fun ⟨j, hj⟩ => by
      obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hj
      exact ⟨i, Subtype.ext hi⟩⟩
  have hext : Measurable fun p : d.Collection × (ι → d.Word) =>
      Function.extend s (Sum.inr ∘ p.2) p.1 := by
    refine Measurable.of_eval fun j => ?_
    by_cases hj : ∃ i, s i = j
    · obtain ⟨i, rfl⟩ := hj
      simp only [s.injective.extend_apply, Function.comp_apply]
      exact measurable_inr.comp ((measurable_pi_apply i).comp measurable_snd)
    · simp only [Function.extend_apply' _ _ _ hj]
      exact (measurable_pi_apply j).comp measurable_fst
  have hocc : MeasurableSet {γ : d.Collection | ∀ i, γ (s i) ∈ Set.range Sum.inr} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i =>
      (measurable_pi_apply (X := fun _ : J => Unit ⊕ d.Word) (s i)) measurableSet_range_inr
  have hemp : MeasurableSet {γ : d.Collection | ∀ i, γ (s i) ∈ Set.range Sum.inl} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i =>
      (measurable_pi_apply (X := fun _ : J => Unit ⊕ d.Word) (s i)) measurableSet_isLeft
  set Φ : d.Collection → ℝ≥0∞ := fun η => ∫⁻ x, f (Function.extend s (Sum.inr ∘ x) η)
    ∂Measure.pi fun i => hist.restrict (slotSet d (s i)) with hΦdef
  have hΦ : Measurable Φ := (hf.comp hext).lintegral_prod_right'
  have hinv : ∀ (η : d.Collection) (y : (j : S) → Unit ⊕ d.Word),
      Φ (Function.updateFinset η S y) = Φ η := by
    intro η y
    refine lintegral_congr fun x => congrArg f (funext fun j => ?_)
    by_cases hj : ∃ i, s i = j
    · obtain ⟨i, rfl⟩ := hj
      rw [s.injective.extend_apply, s.injective.extend_apply]
    · rw [Function.extend_apply' _ _ _ hj, Function.extend_apply' _ _ _ hj]
      have : j ∉ S := fun h => by
        obtain ⟨i, _, hi⟩ := Finset.mem_map.mp h
        exact hj ⟨i, hi⟩
      simp [Function.updateFinset, this]
  have hall : ∀ (P : Set (Unit ⊕ d.Word)) (η : d.Collection)
      (y : (j : S) → Unit ⊕ d.Word),
      (∀ i, Function.updateFinset η S y (s i) ∈ P) ↔ y ∈ Set.univ.pi fun _ : S => P := by
    intro P η y
    have h1 : ∀ i, Function.updateFinset η S y (s i) = y (e i) := fun i => by
      rw [Function.updateFinset, dite_eq_left (hmemS i)]
      rfl
    simp only [h1, Set.mem_univ_pi]
    exact ⟨fun h j => by simpa using h (e.symm j), fun h i => h _⟩
  refine lintegral_eq_of_lmarginal_eq S (hf.indicator hocc) (hΦ.indicator hemp) ?_
  funext η
  have hL : (∫⋯∫⁻_S, {γ : d.Collection | ∀ i, γ (s i) ∈ Set.range Sum.inr}.indicator f
      ∂slotReference d) η = Φ η := by
    unfold lmarginal
    have h1 : ∀ y : (j : S) → Unit ⊕ d.Word,
        {γ : d.Collection | ∀ i, γ (s i) ∈ Set.range Sum.inr}.indicator f
          (Function.updateFinset η S y) =
        (Set.univ.pi fun _ : S => Set.range (Sum.inr : d.Word → Unit ⊕ d.Word)).indicator
          (fun y => f (Function.updateFinset η S y)) y := by
      intro y
      simp only [Set.indicator, Set.mem_ofPred_eq, hall]
    have hm : MeasurableSet
        (Set.univ.pi fun _ : S => Set.range (Sum.inr : d.Word → Unit ⊕ d.Word)) :=
      MeasurableSet.univ_pi fun _ => measurableSet_range_inr
    rw [lintegral_congr h1, lintegral_indicator hm, Measure.restrict_pi_pi]
    have h2 : (Measure.pi fun j : S => (slotReference d j).restrict (Set.range Sum.inr)) =
        (Measure.pi fun j : S => hist.restrict (slotSet d j)).map
          (fun z j => Sum.inr (z j)) := by
      have : ∀ j : S, SigmaFinite ((hist.restrict (slotSet d j)).map
          (Sum.inr : d.Word → Unit ⊕ d.Word)) := fun j => inferInstance
      rw [Measure.pi_map_pi (fun _ => measurable_inr.aemeasurable)]
      congr 1
      funext j
      exact slotReference_isRight (j : J)
    have hinr : Measurable fun (z : S → d.Word) (j : S) => (Sum.inr (z j) : Unit ⊕ d.Word) :=
      Measurable.of_eval fun j => measurable_inr.comp (measurable_pi_apply j)
    have hfu : Measurable fun y : (j : S) → Unit ⊕ d.Word => f (Function.updateFinset η S y) :=
      hf.comp measurable_updateFinset
    rw [h2, lintegral_map hfu hinr]
    have h3 := (measurePreserving_piCongrLeft
      (fun j : S => hist.restrict (slotSet d j)) e).lintegral_comp
      (f := fun z => f (Function.updateFinset η S fun j => Sum.inr (z j))) (hfu.comp hinr)
    rw [← h3]
    refine lintegral_congr fun x => congrArg f (funext fun j => ?_)
    by_cases hj : ∃ i, s i = j
    · obtain ⟨i, rfl⟩ := hj
      rw [s.injective.extend_apply]
      have h4 : (MeasurableEquiv.piCongrLeft (fun _ : S => d.Word) e) x (e i) = x i :=
        MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : S => d.Word) e x i
      simp only [Function.updateFinset, dite_eq_left (hmemS i), Function.comp_apply]
      exact congrArg Sum.inr h4
    · rw [Function.extend_apply' _ _ _ hj]
      have : j ∉ S := fun h => by
        obtain ⟨i, _, hi⟩ := Finset.mem_map.mp h
        exact hj ⟨i, hi⟩
      simp [Function.updateFinset, this]
  have hR : (∫⋯∫⁻_S, {η : d.Collection | ∀ i, η (s i) ∈ Set.range Sum.inl}.indicator Φ
      ∂slotReference d) η = Φ η := by
    unfold lmarginal
    have h1 : ∀ y : (j : S) → Unit ⊕ d.Word,
        {η : d.Collection | ∀ i, η (s i) ∈ Set.range Sum.inl}.indicator Φ
          (Function.updateFinset η S y) =
        (Set.univ.pi fun _ : S => Set.range (Sum.inl : Unit → Unit ⊕ d.Word)).indicator
          (fun _ => Φ η) y := by
      intro y
      simp only [Set.indicator, Set.mem_ofPred_eq, hall, hinv]
    have hm : MeasurableSet
        (Set.univ.pi fun _ : S => Set.range (Sum.inl : Unit → Unit ⊕ d.Word)) :=
      MeasurableSet.univ_pi fun _ => measurableSet_isLeft
    rw [lintegral_congr h1, lintegral_indicator_const hm, Measure.pi_pi]
    simp [slotReference_isLeft]
  rw [hL, hR]

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
/-- Reinsertion of the words of a fixed injective list of slots. -/
theorem lintegral_reinsert {ι : Type*} [Fintype ι] (s : ι ↪ J)
    (H : d.Collection → ℝ≥0∞) (hH : Measurable H) :
    (∫⁻ γ, {γ : d.Collection | ∀ i, γ (s i) ∈ Set.range Sum.inr}.indicator H γ
        ∂collectionReference d.cap) =
      ∫⁻ η, ∫⁻ x, {p : d.Collection × (ι → d.Word) | (∀ i, p.2 i ∈ slotSet d (s i)) ∧
          (∀ i, p.1 (s i) = Sum.inl ()) ∧
          Collection.Valid d.cap (Function.extend s (Sum.inr ∘ p.2) p.1)}.indicator
          (fun p => H (Function.extend s (Sum.inr ∘ p.2) p.1)) (η, x)
        ∂Measure.pi (fun _ : ι => historyReference (rules := d.rules) (budget := d.budget) d.cap)
        ∂collectionReference d.cap := by
  classical
  set hist := historyReference (rules := d.rules) (budget := d.budget) d.cap with hhist
  have hV := measurableSet_valid (d := d)
  set V : Set d.Collection := {γ | Collection.Valid d.cap γ} with hVdef
  have hocc : MeasurableSet {γ : d.Collection | ∀ i, γ (s i) ∈ Set.range Sum.inr} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i =>
      (measurable_pi_apply (X := fun _ : J => Unit ⊕ d.Word) (s i)) measurableSet_range_inr
  have h1 := lintegral_reinsert_pi s (V.indicator H) (hH.indicator hV)
  rw [collectionReference_eq, ← hVdef]
  have h2 : (∫⁻ γ, {γ : d.Collection | ∀ i, γ (s i) ∈ Set.range Sum.inr}.indicator H γ
      ∂(Measure.pi (slotReference d)).restrict V) =
      ∫⁻ γ, {γ : d.Collection | ∀ i, γ (s i) ∈ Set.range Sum.inr}.indicator
        (V.indicator H) γ ∂Measure.pi (slotReference d) := by
    rw [← lintegral_indicator hV]
    refine lintegral_congr fun γ => ?_
    rw [Set.indicator_indicator, Set.indicator_indicator, Set.inter_comm]
  rw [h2, h1, ← lintegral_indicator hV]
  have hl : ∀ (η : d.Collection) i, η (s i) ∈ Set.range (Sum.inl : Unit → Unit ⊕ d.Word) ↔
      η (s i) = Sum.inl () := fun η i =>
    ⟨fun ⟨u, hu⟩ => hu.symm, fun h => ⟨(), h.symm⟩⟩
  have hpi : (Measure.pi fun i => hist.restrict (slotSet d (s i))) =
      (Measure.pi fun _ : ι => hist).restrict (Set.univ.pi fun i => slotSet d (s i)) :=
    (Measure.restrict_pi_pi _ _).symm
  have hm : MeasurableSet (Set.univ.pi fun i => slotSet d (s i)) :=
    MeasurableSet.univ_pi fun i => measurableSet_slotSet _
  refine lintegral_congr fun η => ?_
  by_cases h0 : η ∈ {η : d.Collection | ∀ i, η (s i) ∈ Set.range Sum.inl}
  · rw [Set.indicator_of_mem h0, hpi, ← lintegral_indicator hm]
    have h0' : ∀ i, η (s i) = Sum.inl () := fun i => (hl η i).mp (h0 i)
    by_cases hη : η ∈ V
    · rw [Set.indicator_of_mem hη]
      refine lintegral_congr fun x => ?_
      by_cases hc : (∀ i, x i ∈ slotSet d (s i)) ∧
          Function.extend s (Sum.inr ∘ x) η ∈ V
      · rw [Set.indicator_of_mem (Set.mem_univ_pi.mpr hc.1), Set.indicator_of_mem hc.2,
          Set.indicator_of_mem (by exact ⟨hc.1, h0', hc.2⟩)]
      · rw [Set.indicator_of_notMem
          (s := {p : d.Collection × (ι → d.Word) | (∀ i, p.2 i ∈ slotSet d (s i)) ∧
            (∀ i, p.1 (s i) = Sum.inl ()) ∧
            Collection.Valid d.cap (Function.extend s (Sum.inr ∘ p.2) p.1)})
          (a := (η, x)) fun h => hc ⟨h.1, h.2.2⟩]
        exact Set.indicator_apply_eq_zero.mpr fun hx => Set.indicator_of_notMem (s := V)
          (fun hv => hc ⟨Set.mem_univ_pi.mp hx, hv⟩) _
    · rw [Set.indicator_of_notMem hη]
      refine (lintegral_congr fun x => ?_).trans lintegral_zero
      refine Set.indicator_apply_eq_zero.mpr fun _ => Set.indicator_of_notMem (s := V)
        (fun hv => hη (valid_of_valid_extend h0' hv)) _
  · rw [Set.indicator_of_notMem h0]
    symm
    refine Set.indicator_apply_eq_zero.mpr fun _ => ?_
    refine (lintegral_congr fun x => ?_).trans lintegral_zero
    exact Set.indicator_of_notMem (fun h => h0 fun i => (hl η i).mpr (h.2.1 i)) _

/-- The pairs of a collection and words that can be inserted at the chosen slots. -/
@[expose] def reinsertSet {ι : Type*} (s : ι ↪ J) : Set (d.Collection × (ι → d.Word)) :=
  {p | (∀ i, p.2 i ∈ slotSet d (s i)) ∧ (∀ i, p.1 (s i) = Sum.inl ()) ∧
    Collection.Valid d.cap (Function.extend s (Sum.inr ∘ p.2) p.1)}

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] [IsFiniteMeasure (historyReference (rules := d.rules) (budget := d.budget) d.cap)] in
theorem measurable_extend_slots {ι : Type*} (s : ι ↪ J) :
    Measurable fun p : d.Collection × (ι → d.Word) =>
      Function.extend s (Sum.inr ∘ p.2) p.1 := by
  refine Measurable.of_eval fun j => ?_
  by_cases hj : ∃ i, s i = j
  · obtain ⟨i, rfl⟩ := hj
    simp only [s.injective.extend_apply, Function.comp_apply]
    exact measurable_inr.comp ((measurable_pi_apply i).comp measurable_snd)
  · simp only [Function.extend_apply' _ _ _ hj]
    exact (measurable_pi_apply j).comp measurable_fst

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R]
  [IsFiniteMeasure (historyReference (rules := d.rules) (budget := d.budget) d.cap)] in
theorem measurableSet_reinsertSet {ι : Type*} [Countable ι] (s : ι ↪ J) :
    MeasurableSet (reinsertSet (d := d) s) := by
  have h1 : MeasurableSet {p : d.Collection × (ι → d.Word) | ∀ i, p.2 i ∈ slotSet d (s i)} :=
    measurableSet_setOfPred.mpr (Measurable.forall fun i => measurableSet_setOfPred.mp
      (((measurable_pi_apply i).comp measurable_snd) (measurableSet_slotSet (d := d) (s i))))
  have h2 : MeasurableSet {p : d.Collection × (ι → d.Word) | ∀ i, p.1 (s i) = Sum.inl ()} := by
    refine measurableSet_setOfPred.mpr (Measurable.forall fun i => measurableSet_setOfPred.mp ?_)
    have : {p : d.Collection × (ι → d.Word) | p.1 (s i) = Sum.inl ()} =
        (fun p : d.Collection × (ι → d.Word) => p.1 (s i)) ⁻¹' Set.range Sum.inl := by
      ext p
      exact ⟨fun h => ⟨(), h.symm⟩, fun ⟨u, hu⟩ => hu.symm⟩
    rw [this]
    exact ((measurable_pi_apply (s i)).comp measurable_fst) measurableSet_isLeft
  exact h1.inter (h2.inter (measurable_extend_slots s (measurableSet_valid (d := d))))

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
/-- The reinsertion formula for bounded real functions. -/
theorem integral_reinsert {ι : Type*} [Fintype ι] (s : ι ↪ J)
    [IsFiniteMeasure (collectionReference (rules := d.rules) (budget := d.budget) d.cap)]
    (H : d.Collection → ℝ) (hH : Measurable H) (M : ℝ) (hM : ∀ γ, |H γ| ≤ M) :
    (∫ γ, {γ : d.Collection | ∀ i, γ (s i) ∈ Set.range Sum.inr}.indicator H γ
        ∂collectionReference d.cap) =
      ∫ η, ∫ x, (reinsertSet (d := d) s).indicator
          (fun p => H (Function.extend s (Sum.inr ∘ p.2) p.1)) (η, x)
        ∂Measure.pi (fun _ : ι => historyReference (rules := d.rules) (budget := d.budget) d.cap)
        ∂collectionReference d.cap := by
  classical
  set hist := historyReference (rules := d.rules) (budget := d.budget) d.cap with hhist
  set ref := collectionReference (rules := d.rules) (budget := d.budget) d.cap with href
  set Q : Set (d.Collection × (ι → d.Word)) := reinsertSet (d := d) s with hQ
  have hext := measurable_extend_slots (d := d) s
  have hQm : MeasurableSet Q := measurableSet_reinsertSet s
  have hocc : MeasurableSet {γ : d.Collection | ∀ i, γ (s i) ∈ Set.range Sum.inr} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i =>
      (measurable_pi_apply (X := fun _ : J => Unit ⊕ d.Word) (s i)) measurableSet_range_inr
  have hbase : ∀ G : d.Collection → ℝ, Measurable G → (∀ γ, 0 ≤ G γ) → (∀ γ, G γ ≤ 2 * M) →
      (∫ γ, {γ : d.Collection | ∀ i, γ (s i) ∈ Set.range Sum.inr}.indicator G γ ∂ref) =
        ∫ η, ∫ x, Q.indicator (fun p => G (Function.extend s (Sum.inr ∘ p.2) p.1)) (η, x)
          ∂Measure.pi (fun _ : ι => hist) ∂ref := by
    intro G hG h0 h2
    have hm : Measurable
        (Q.indicator fun p => G (Function.extend s (Sum.inr ∘ p.2) p.1)) :=
      (hG.comp hext).indicator hQm
    have h0' : ∀ p, 0 ≤ Q.indicator (fun p => G (Function.extend s (Sum.inr ∘ p.2) p.1)) p :=
      fun p => Set.indicator_nonneg (fun _ _ => h0 _) p
    have h2' : ∀ p, ‖Q.indicator (fun p => G (Function.extend s (Sum.inr ∘ p.2) p.1)) p‖ ≤
        2 * M := by
      intro p
      rw [Real.norm_of_nonneg (h0' p)]
      exact Set.indicator_apply_le' (fun _ => h2 _) fun _ => (h0 p.1).trans (h2 p.1)
    have hint : ∀ η : d.Collection, Integrable
        (fun x => Q.indicator (fun p => G (Function.extend s (Sum.inr ∘ p.2) p.1)) (η, x))
        (Measure.pi fun _ : ι => hist) := fun η =>
      Integrable.of_bound (hm.comp measurable_prodMk_left).aestronglyMeasurable (2 * M)
        (ae_of_all _ fun x => h2' _)
    have hinner : ∀ η : d.Collection,
        ENNReal.ofReal (∫ x, Q.indicator
          (fun p => G (Function.extend s (Sum.inr ∘ p.2) p.1)) (η, x)
          ∂Measure.pi (fun _ : ι => hist)) =
        ∫⁻ x, Q.indicator (fun p => ENNReal.ofReal (G (Function.extend s (Sum.inr ∘ p.2) p.1)))
          (η, x) ∂Measure.pi (fun _ : ι => hist) := by
      intro η
      rw [ofReal_integral_eq_lintegral_ofReal (hint η) (ae_of_all _ fun x => h0' _)]
      refine lintegral_congr fun x => ?_
      by_cases hx : (η, x) ∈ Q
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, ENNReal.ofReal_zero]
    have hout : AEStronglyMeasurable (fun η : d.Collection => ∫ x, Q.indicator
        (fun p => G (Function.extend s (Sum.inr ∘ p.2) p.1)) (η, x)
        ∂Measure.pi (fun _ : ι => hist)) ref :=
      hm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    rw [integral_eq_lintegral_of_nonneg_ae
        (ae_of_all _ fun γ => Set.indicator_nonneg (fun _ _ => h0 _) γ)
        (hG.indicator hocc).aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae
        (ae_of_all _ fun η => integral_nonneg fun x => h0' _) hout]
    congr 1
    rw [lintegral_congr hinner]
    have h := lintegral_reinsert s (fun γ => ENNReal.ofReal (G γ)) hG.ennreal_ofReal
    refine Eq.trans (lintegral_congr fun γ => ?_) h
    by_cases hγ : γ ∈ {γ : d.Collection | ∀ i, γ (s i) ∈ Set.range Sum.inr}
    · rw [Set.indicator_of_mem hγ, Set.indicator_of_mem hγ]
    · rw [Set.indicator_of_notMem hγ, Set.indicator_of_notMem hγ, ENNReal.ofReal_zero]
  have hM0 : ∀ γ : d.Collection, 0 ≤ M := fun γ => (abs_nonneg _).trans (hM γ)
  have hA := hbase (fun γ => H γ + M) (hH.add_const M)
    (fun γ => by have := (abs_le.mp (hM γ)).1; linarith)
    (fun γ => by have := (abs_le.mp (hM γ)).2; linarith)
  have hB := hbase (fun _ => |M|) measurable_const (fun _ => abs_nonneg _)
    (fun γ => by rw [abs_of_nonneg (hM0 γ)]; linarith [hM0 γ])
  have hC := hbase (fun _ => |M| - M) measurable_const
    (fun _ => sub_nonneg.mpr (le_abs_self _))
    (fun γ => by rw [abs_of_nonneg (hM0 γ)]; linarith [hM0 γ])
  have hsplit : ∀ γ : d.Collection, H γ = (H γ + M) - |M| + (|M| - M) := fun γ => by ring
  have hbound : ∀ (G : d.Collection → ℝ), Measurable G → ∀ B : ℝ, (∀ γ, |G γ| ≤ B) →
      Integrable ({γ : d.Collection | ∀ i, γ (s i) ∈ Set.range Sum.inr}.indicator G) ref ∧
      (∀ η, Integrable (fun x => Q.indicator
        (fun p => G (Function.extend s (Sum.inr ∘ p.2) p.1)) (η, x))
        (Measure.pi fun _ : ι => hist)) ∧
      Integrable (fun η => ∫ x, Q.indicator
        (fun p => G (Function.extend s (Sum.inr ∘ p.2) p.1)) (η, x)
        ∂Measure.pi (fun _ : ι => hist)) ref := by
    intro G hG B hB
    have hm : Measurable
        (Q.indicator fun p => G (Function.extend s (Sum.inr ∘ p.2) p.1)) :=
      (hG.comp hext).indicator hQm
    have hb : ∀ p, ‖Q.indicator (fun p => G (Function.extend s (Sum.inr ∘ p.2) p.1)) p‖ ≤ B := by
      intro p
      refine (norm_indicator_eq_indicator_norm _ _).trans_le ?_
      exact Set.indicator_apply_le' (fun _ => hB _) fun _ => (abs_nonneg _).trans (hB p.1)
    have hint : ∀ η : d.Collection, Integrable
        (fun x => Q.indicator (fun p => G (Function.extend s (Sum.inr ∘ p.2) p.1)) (η, x))
        (Measure.pi fun _ : ι => hist) := fun η =>
      Integrable.of_bound (hm.comp measurable_prodMk_left).aestronglyMeasurable B
        (ae_of_all _ fun x => hb _)
    refine ⟨Integrable.of_bound (hG.indicator hocc).aestronglyMeasurable B
      (ae_of_all _ fun γ => ?_), hint, ?_⟩
    · refine (norm_indicator_eq_indicator_norm _ _).trans_le ?_
      exact Set.indicator_apply_le' (fun _ => hB _) fun _ => (abs_nonneg _).trans (hB γ)
    · refine Integrable.of_bound
        hm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
        (B * (Measure.pi fun _ : ι => hist).real Set.univ) (ae_of_all _ fun η => ?_)
      exact norm_integral_le_of_norm_le_const (ae_of_all _ fun x => hb _)
  have i1 := hbound (fun γ => H γ + M) (hH.add_const M) (M + |M|) fun γ =>
    (abs_add_le _ _).trans (add_le_add (hM γ) le_rfl)
  have i2 := hbound (fun _ => |M|) measurable_const |M| fun _ => (abs_abs _).le
  have i3 := hbound (fun _ => |M| - M) measurable_const (|(|M| - M)|) fun _ => le_rfl
  have hL : ∀ γ : d.Collection,
      {γ : d.Collection | ∀ i, γ (s i) ∈ Set.range Sum.inr}.indicator H γ =
        {γ : d.Collection | ∀ i, γ (s i) ∈ Set.range Sum.inr}.indicator (fun γ => H γ + M) γ -
        {γ : d.Collection | ∀ i, γ (s i) ∈ Set.range Sum.inr}.indicator (fun _ => |M|) γ +
        {γ : d.Collection | ∀ i, γ (s i) ∈ Set.range Sum.inr}.indicator (fun _ => |M| - M) γ := by
    intro γ
    simp only [Set.indicator]
    split_ifs
    · exact hsplit γ
    · simp
  have hRx : ∀ (η : d.Collection) (x : ι → d.Word),
      Q.indicator (fun p => H (Function.extend s (Sum.inr ∘ p.2) p.1)) (η, x) =
        Q.indicator (fun p => H (Function.extend s (Sum.inr ∘ p.2) p.1) + M) (η, x) -
        Q.indicator (fun _ => |M|) (η, x) + Q.indicator (fun _ => |M| - M) (η, x) := by
    intro η x
    simp only [Set.indicator]
    split_ifs
    · exact hsplit _
    · simp
  have hR : ∀ η : d.Collection,
      (∫ x, Q.indicator (fun p => H (Function.extend s (Sum.inr ∘ p.2) p.1)) (η, x)
        ∂Measure.pi (fun _ : ι => hist)) =
      (∫ x, Q.indicator (fun p => H (Function.extend s (Sum.inr ∘ p.2) p.1) + M) (η, x)
        ∂Measure.pi (fun _ : ι => hist)) -
      (∫ x, Q.indicator (fun _ => |M|) (η, x) ∂Measure.pi (fun _ : ι => hist)) +
      ∫ x, Q.indicator (fun _ => |M| - M) (η, x) ∂Measure.pi (fun _ : ι => hist) := by
    intro η
    have k : Integrable (fun x =>
        Q.indicator (fun p => H (Function.extend s (Sum.inr ∘ p.2) p.1) + M) (η, x) -
        Q.indicator (fun _ => |M|) (η, x)) (Measure.pi fun _ : ι => hist) :=
      (i1.2.1 η).sub (i2.2.1 η)
    rw [integral_congr_ae (ae_of_all _ (hRx η)), integral_add k (i3.2.1 η),
      integral_sub (i1.2.1 η) (i2.2.1 η)]
  have j1 : Integrable (fun γ =>
      {γ : d.Collection | ∀ i, γ (s i) ∈ Set.range Sum.inr}.indicator (fun γ => H γ + M) γ -
      {γ : d.Collection | ∀ i, γ (s i) ∈ Set.range Sum.inr}.indicator (fun _ => |M|) γ) ref :=
    i1.1.sub i2.1
  rw [integral_congr_ae (ae_of_all _ hL), integral_add j1 i3.1, integral_sub i1.1 i2.1,
    hA, hB, hC]
  have j2 : Integrable (fun η =>
      (∫ x, Q.indicator (fun p => H (Function.extend s (Sum.inr ∘ p.2) p.1) + M) (η, x)
        ∂Measure.pi (fun _ : ι => hist)) -
      ∫ x, Q.indicator (fun _ => |M|) (η, x) ∂Measure.pi (fun _ : ι => hist)) ref :=
    i1.2.2.sub i2.2.2
  rw [integral_congr_ae (ae_of_all _ hR), integral_add j2 i3.2.2, integral_sub i1.2.2 i2.2.2]

end Marginal

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [NeZero R] in
/-- The successive insertions of words with distinct slots fill those slots. -/
theorem insertMany_eq_extend {m : ℕ} {S : Finset (Finset (Fin m))} (g : S → d.Word)
    (γ : d.Collection) (s : S ↪ J) (hs : ∀ i, g i ∈ slotSet d (s i)) :
    insertMany d g γ = Function.extend s (Sum.inr ∘ g) γ := by
  classical
  have hins : ∀ (η : d.Collection) (i : S),
      Collection.insert η (g i) = Function.update η (s i) (Sum.inr (g i)) := by
    intro η i
    have hne : (g i).1.failures.Nonempty := ⟨s i, (hs i).1⟩
    have hmin : (g i).1.failures.min' hne = s i :=
      le_antisymm (Finset.min'_le _ _ (hs i).1) (Finset.le_min' _ _ _ (hs i).2)
    unfold Hist.Collection.insert
    rw [dite_eq_left hne, hmin]
  have key : ∀ (l : List S) (η : d.Collection),
      (∀ i ∈ l, (l.foldl (fun η j => Collection.insert η (g j)) η) (s i) = Sum.inr (g i)) ∧
      (∀ j, (∀ i ∈ l, s i ≠ j) → (l.foldl (fun η j => Collection.insert η (g j)) η) j = η j) := by
    intro l
    induction l with
    | nil => exact fun η => ⟨fun i hi => absurd hi List.not_mem_nil, fun j _ => rfl⟩
    | cons a l ih =>
      intro η
      obtain ⟨h1, h2⟩ := ih (Collection.insert η (g a))
      refine ⟨fun i hi => ?_, fun j hj => ?_⟩
      · rw [List.foldl_cons]
        by_cases hil : i ∈ l
        · exact h1 i hil
        have hia : i = a := (List.mem_cons.mp hi).resolve_right hil
        subst hia
        rw [h2 (s i) fun k hk h => hil (s.injective h ▸ hk), hins, Function.update_self]
      · rw [List.foldl_cons, h2 j fun i hi => hj i (List.mem_cons_of_mem _ hi), hins,
          Function.update_of_ne (hj a List.mem_cons_self).symm]
  funext j
  unfold insertMany
  obtain ⟨h1, h2⟩ := key S.attach.toList γ
  by_cases hj : ∃ i, s i = j
  · obtain ⟨i, rfl⟩ := hj
    rw [s.injective.extend_apply]
    exact h1 i (Finset.mem_toList.mpr (Finset.mem_attach _ _))
  · rw [Function.extend_apply' _ _ _ hj]
    exact h2 j fun i _ h => hj ⟨i, h⟩

end SigmaModel.HistoryJetInsertion
