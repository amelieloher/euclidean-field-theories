module

public import SigmaModel.Statements.Tilt.Shared
public import SigmaModel.Proofs.Hist.RunLaw.Recovery
public import SigmaModel.Proofs.Compact.GridFacts.Weights
public import SigmaModel.Proofs.Hist.ObservationKernel.Tools

/-!
# Measure theory and support facts for the assembly of `TiltReplay`
-/

@[expose] public section

open MeasureTheory ProbabilityTheory SigmaModel.Compact SigmaModel.Tilt SigmaModel.Hist
open scoped ENNReal

namespace SigmaModel.Tilt.ReplayAsm

/-- A pushforward of a draw in two stages. -/
theorem marginal {P W Q H : Type*} [MeasurableSpace P] [MeasurableSpace W] [MeasurableSpace Q]
    [MeasurableSpace H] (N : Measure P) [SFinite N] (κ : Kernel P Q) [IsSFiniteKernel κ]
    {f : P → W} (hf : Measurable f) {k : Q → H} (hk : Measurable k) (ν : Measure W)
    (hν : N.map f = ν) (D : W → Measure H) (T : Measure (W × H))
    (hT : ∀ A, MeasurableSet A → T A = ∫⁻ w, D w {h | (w,h) ∈ A} ∂ν)
    (hD : ∀ A : Set (W × H), MeasurableSet A → Measurable fun w => D w {h | (w,h) ∈ A})
    (hκ : ∀ᵐ p ∂N, (κ p).map k = D (f p)) :
    (N ⊗ₘ κ).map (fun q => (f q.1, k q.2)) = T := by
  have hm : Measurable fun q : P × Q => (f q.1, k q.2) :=
    (hf.comp measurable_fst).prodMk (hk.comp measurable_snd)
  ext A hA
  rw [Measure.map_apply hm hA, Measure.compProd_apply (hm hA), hT A hA, ← hν,
    lintegral_map (hD A hA) hf]
  refine lintegral_congr_ae ?_
  filter_upwards [hκ] with p hp
  have hA' : MeasurableSet {h | (f p,h) ∈ A} := measurable_prodMk_left hA
  rw [← hp]
  exact (Measure.map_apply hk hA').symm

theorem measurable_section {W H : Type*} [MeasurableSpace W] [MeasurableSpace H] (ρ : Measure H)
    [SFinite ρ] {f : W × H → ℝ≥0∞} (hf : Measurable f) (A : Set (W × H))
    (hA : MeasurableSet A) :
    Measurable fun w => (ρ.withDensity fun h => f (w,h)) {h | (w,h) ∈ A} := by
  have h := (hf.indicator hA).lintegral_prod_right' (ν := ρ)
  refine (congrArg Measurable (funext fun w => ?_)).mp h
  have hAw : MeasurableSet {h : H | (w,h) ∈ A} := measurable_prodMk_left hA
  rw [withDensity_apply _ hAw, ← lintegral_indicator hAw]
  rfl

theorem prod_section {W H : Type*} [MeasurableSpace W] [MeasurableSpace H] (ν : Measure W)
    [SFinite ν] (ρ : Measure H) [SFinite ρ] {f : W × H → ℝ≥0∞} (hf : Measurable f)
    (A : Set (W × H)) (hA : MeasurableSet A) :
    ((ν.prod ρ).withDensity f) A =
      ∫⁻ w, (ρ.withDensity fun h => f (w,h)) {h | (w,h) ∈ A} ∂ν := by
  rw [withDensity_apply _ hA, ← lintegral_indicator hA,
    lintegral_prod _ (hf.indicator hA).aemeasurable]
  refine lintegral_congr fun w => ?_
  have hAw : MeasurableSet {h : H | (w,h) ∈ A} := measurable_prodMk_left hA
  rw [withDensity_apply _ hAw, ← lintegral_indicator hAw]
  rfl

section words
variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  {d : StepData X Y (Site R R) J n}

theorem measurable_state_word {ι α γ : Type*} [Countable ι] {M : ι → Type*}
    [∀ i, MeasurableSpace (M i)] [MeasurableSpace α] [MeasurableSpace γ]
    (G : (Σ i, M i) → α → γ) (h : ∀ i, Measurable fun q : M i × α => G ⟨i, q.1⟩ q.2) :
    Measurable fun z : α × (Σ i, M i) => G z.2 z.1 := by
  have h' : Measurable fun q : (Σ i, M i) × α => G q.1 q.2 :=
    MovesMixture.measurable_sigma_prod h
  exact h'.comp measurable_swap

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem measurable_forwardDensity (hr : ∀ j, (d.rules j).Normalized)
    (F : Finset (J × ℕ)) :
    Measurable fun z : State X Y n × d.Word => ENNReal.ofReal (d.forwardDensity F z.1 z.2) :=
  measurable_state_word (M := fun s : Shape J d.budget => (s.1 → ℝ) × Marks d.rules s)
    (fun g r => ENNReal.ofReal (d.forwardDensity F r g))
    fun s => HistoryRunLaw.measurable_forwardDensity_shape hr F s

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [LinearOrder J] [NeZero R] in
theorem sFinite_wordReference (hr : ∀ j, (d.rules j).Normalized) :
    SFinite (wordReference (rules := d.rules) (budget := d.budget)) := by
  have hm : ∀ (s : Shape J d.budget) (i : Fin s.2.1.val),
      IsProbabilityMeasure (markReference (rules := d.rules) s i) := fun s i =>
    HistoryRunLaw.isProbability_markRef hr (s.2.2 i).1 (s.2.2 i).2
  have : ∀ s : Shape J d.budget, SFinite
      (((Measure.pi fun _ : s.1 => priorityReference).prod
        (Measure.pi (markReference (rules := d.rules) s))).map
          (Sigma.mk (β := fun s : Shape J d.budget => (s.1 → ℝ) × Marks d.rules s) s)) := by
    intro s
    have := hm s
    infer_instance
  unfold wordReference
  infer_instance

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem measurable_density_section (hr : ∀ j, (d.rules j).Normalized) (v : Config X n) :
    Measurable fun z : Config Y n × d.Word =>
      ENNReal.ofReal (d.forwardDensity ∅ (v,z.1) z.2) := by
  have h := measurable_forwardDensity (d := d) hr ∅
  have hq : Measurable fun z : Config Y n × d.Word => (((v,z.1),z.2) : State X Y n × d.Word) :=
    (measurable_const.prodMk measurable_fst).prodMk measurable_snd
  have h' := Measurable.comp h hq
  exact h'

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem measurable_wordDraw (hr : ∀ j, (d.rules j).Normalized) (v : Config X n)
    (A : Set (Config Y n × d.Word)) (hA : MeasurableSet A) :
    Measurable fun w : Config Y n => wordDraw d (v,w) {h | (w,h) ∈ A} := by
  have := sFinite_wordReference (d := d) hr
  exact measurable_section
    (wordReference.restrict {h : d.Word | h.Valid ∧ h.1.1 = Finset.univ})
    (measurable_density_section hr v) A hA

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem measurable_runState_word (hr : ∀ j, (d.rules j).Normalized) :
    Measurable fun z : State X Y n × d.Word => runState z.1 z.2.attempts :=
  measurable_fst.comp (HistoryRunLaw.measurable_finish (d := d) hr)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem measurableSet_failures (A : Finset J) :
    MeasurableSet {z : d.Word × d.Word | A ⊆ z.1.1.failures ∪ z.2.1.failures} := by
  have h1 : ∀ B : Finset J, MeasurableSet {h : d.Word | h.1.failures = B} := by
    intro B
    refine MovesMixture.measurableSet_sigma_iff.mpr fun s => ?_
    by_cases h : s.failures = B
    · exact (congrArg MeasurableSet (Set.ext fun x => (iff_of_true h trivial).symm)).mp
        MeasurableSet.univ
    · exact (congrArg MeasurableSet (Set.ext fun x => (iff_of_false h not_false).symm)).mp
        MeasurableSet.empty
  have : {z : d.Word × d.Word | A ⊆ z.1.1.failures ∪ z.2.1.failures} =
      ⋃ B : Finset J, ⋃ B' : Finset J, ⋃ _ : A ⊆ B ∪ B',
        {h : d.Word | h.1.failures = B} ×ˢ {h : d.Word | h.1.failures = B'} := by
    ext z
    simp
  rw [this]
  exact MeasurableSet.iUnion fun B => MeasurableSet.iUnion fun B' => MeasurableSet.iUnion fun _ =>
    (h1 B).prod (h1 B')

end words

theorem closure_lift {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] {s : Set A}
    {T : Set (A × B)} {v : A} {w : B} (hv : v ∈ closure s) {P : A → Prop}
    (hP : ∀ᶠ q in nhds v, P q) (h : ∀ q ∈ s, P q → (q,w) ∈ T) : (v,w) ∈ closure T := by
  rw [mem_closure_iff_nhds]
  intro N hN
  have hN' : ∀ᶠ q in nhds v, (q,w) ∈ N :=
    (Continuous.prodMk_left w).continuousAt.eventually hN
  obtain ⟨q, hq1, hq2, hq3⟩ :=
    ((mem_closure_iff_frequently.mp hv).and_eventually (hP.and hN')).exists
  exact ⟨(q,w), hq3, h q hq1 hq2⟩

section grid
variable {g : Grid} {n : ℕ} [LinearOrder g.TestLabel]

theorem forwardDraw_apply {d : StepData g.X g.Y g.Y g.TestLabel n}
    (hr : ∀ j, (d.rules j).Normalized) (φ : ℝ → ℝ) (t : Tests) (v : Config g.X n)
    [SFinite (g.noiseLaw φ t d.b v)]
    (A : Set (Config g.Y n × d.Word)) (hA : MeasurableSet A) :
    forwardDraw d φ t v A =
      ∫⁻ w, wordDraw d (v,w) {h | (w,h) ∈ A} ∂g.noiseLaw φ t d.b v := by
  have := sFinite_wordReference (d := d) hr
  exact prod_section (g.noiseLaw φ t d.b v)
    (wordReference.restrict {h : d.Word | h.Valid ∧ h.1.1 = Finset.univ})
    (measurable_density_section hr v) A hA

omit [LinearOrder g.TestLabel] in
theorem inWeight_pos {d : StepData g.X g.Y g.Y g.TestLabel n} {φ : ℝ → ℝ} {t : Tests}
    {U : Config g.X n → ℝ} (hchart : d.chart = {r | r.1 ∈ chart t.τ})
    (hfine : ∀ x, ∀ r ∈ d.chart, d.cutoff (Sum.inl x) r = t.χ r.1 x)
    (hobs : ∀ y, ∀ r ∈ d.chart, d.cutoff (Sum.inr y) r =
      t.noiseCut.f (g.noiseChord φ r.1 r.2 y))
    (b : ℝ) (q : Config g.X n) (w : Config g.Y n) (hq : 0 < compactWeight t b U q)
    (hw : ∀ y, 0 < t.noiseCut.f (g.noiseChord φ q w y)) : 0 < d.inWeight (q,w) := by
  have hqc : q ∈ chart t.τ := by
    by_contra h
    unfold compactWeight at hq
    rw [ite_eq_right h] at hq
    exact lt_irrefl _ hq
  have hrc : (q,w) ∈ d.chart := by rw [hchart]; exact hqc
  have hχ : 0 < ∏ x, t.χ q x := by
    unfold compactWeight at hq
    rw [ite_eq_left hqc] at hq
    exact (mul_pos_iff_of_pos_left (Real.exp_pos _)).mp hq
  unfold StepData.inWeight
  rw [ite_eq_left hrc, Fintype.prod_sum_type]
  refine mul_pos (Real.exp_pos _) (mul_pos ?_ ?_)
  · rw [Finset.prod_congr rfl fun x _ => hfine x (q,w) hrc]; exact hχ
  · rw [Finset.prod_congr rfl fun y _ => hobs y (q,w) hrc]
    exact Finset.prod_pos fun y _ => hw y

omit [LinearOrder g.TestLabel] in
theorem ae_noise {φ : ℝ → ℝ} {t : Tests} {b : ℝ} {v : Config g.X n} {P : Config g.Y n → Prop}
    (hwm : Measurable fun w : Config g.Y n => g.noiseWeight φ t b v w)
    (h : ∀ w, (∀ y, 0 < t.noiseCut.f (g.noiseChord φ v w y)) → P w) :
    ∀ᵐ w ∂g.noiseLaw φ t b v, P w := by
  unfold Grid.noiseLaw normalize
  refine Measure.ae_smul_measure ?_ _
  refine (ae_withDensity_iff hwm.ennreal_ofReal).mpr (Filter.Eventually.of_forall fun w hw => ?_)
  have hw0 : 0 < g.noiseWeight φ t b v w := ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr hw)
  refine h w fun y => ?_
  refine lt_of_le_of_ne (t.noiseCut.bounds _).1 fun h => ?_
  unfold Grid.noiseWeight at hw0
  rw [Finset.prod_eq_zero (Finset.mem_univ y) h.symm, mul_zero] at hw0
  exact lt_irrefl _ hw0

omit [LinearOrder g.TestLabel] in
/-- The condition on the observation is open in the fine field. -/
theorem cut_open {φ : ℝ → ℝ} {t : Tests} {v : Config g.X n} (w : Config g.Y n)
    (hmean : ∀ y, 1/2 ≤ ‖g.mean φ v y‖)
    (hcut : ∀ y, 0 < t.noiseCut.f (g.noiseChord φ v w y)) :
    ∀ᶠ q in nhds v, ∀ y, 0 < t.noiseCut.f (g.noiseChord φ q w y) := by
  have hmc : ∀ y, Continuous fun q : Config g.X n => g.mean φ q y := by
    intro y; unfold Grid.mean; fun_prop
  refine Filter.eventually_all.mpr fun y => ?_
  have hne : ‖g.mean φ v y‖ ≠ 0 := by have := hmean y; linarith
  have h1 : ContinuousAt (fun q : Config g.X n => g.noiseChord φ q w y) v := by
    unfold Grid.noiseChord hat
    exact (continuousAt_const.sub
      (((hmc y).norm.continuousAt.inv₀ hne).smul (hmc y).continuousAt)).norm
  have hc : ContinuousAt (fun q : Config g.X n => t.noiseCut.f (g.noiseChord φ q w y)) v :=
    ContinuousAt.comp (g := t.noiseCut.f) t.noiseCut.smooth.continuous.continuousAt h1
  exact hc.eventually (lt_mem_nhds (hcut y))

omit [LinearOrder g.TestLabel] in
/-- The observation drawn above a point of the support lies in the input support. -/
theorem noise_support {d : StepData g.X g.Y g.Y g.TestLabel n} {φ : ℝ → ℝ} {t : Tests}
    {U : Config g.X n → ℝ} {S : Config g.Y n → Config g.X n} {θ : ℝ} {a : Allocation g}
    (hd : ObservationStep g d φ t U S θ a) (b : ℝ) (v : Config g.X n)
    (hv : v ∈ closure {q | 0 < compactWeight t b U q})
    (hmean : ∀ y, 1/2 ≤ ‖g.mean φ v y‖) :
    ∀ᵐ w ∂g.noiseLaw φ t d.b v, (v,w) ∈ d.inputSupport := by
  have hchart := hd.2.2.2.1
  have hfine := hd.2.2.2.2.2.2.2.2.1
  have hobs := hd.2.2.2.2.2.2.2.2.2.1
  have hwm : Measurable fun w : Config g.Y n => g.noiseWeight φ t d.b v w := by
    have h0 := HistoryObservationKernel.measurable_noiseWeight g φ t d.b (n := n)
    have hq : Measurable fun w : Config g.Y n => ((v,w) : Config g.X n × Config g.Y n) :=
      measurable_const.prodMk measurable_id
    have h' := Measurable.comp h0 hq
    exact h'
  refine ae_noise hwm fun w hcut => ?_
  exact closure_lift hv (cut_open w hmean hcut) fun q hq1 hq2 =>
    inWeight_pos hchart hfine hobs b q w hq1 hq2

end grid
end SigmaModel.Tilt.ReplayAsm
