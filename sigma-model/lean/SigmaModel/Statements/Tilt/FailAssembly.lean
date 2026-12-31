module

public import SigmaModel.Statements.Tilt.LargeRules
public import SigmaModel.Statements.Tilt.Failures
public import SigmaModel.Statements.Tilt.FailRuns
public import SigmaModel.Statements.Hist.Law
public import SigmaModel.Statements.Hist.Rates
public import SigmaModel.Statements.Cal.Reference
public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

/-!
# l.tilt.fail for the recorded runs, assembly (P2:L5540–5580)
The failure bound of one reference step comes from the insertion balance, the birth rates and
the word sum of Hist. It is iterated from the coarse end. The recorded lift of `U_i` has at most
the entropy of the tilt, and `TiltFail` counts the translates.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory SigmaModel.Tilt SigmaModel.Compact
open SigmaModel.Stiff
open scoped ENNReal

namespace SigmaModel.Tilt.FailAsm

section abstractPart
variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]

theorem lintegral_density (P : Measure Ω) [IsProbabilityMeasure P] {g : Ω → X} (hg : Measurable g)
    (ν : Measure X) [IsProbabilityMeasure ν] (hac : ν ≪ P.map g) :
    ∫⁻ z, ν.rnDeriv (P.map g) (g z) ∂P = 1 := by
  have : IsProbabilityMeasure (P.map g) := ⟨by rw [Measure.map_apply hg MeasurableSet.univ]; simp⟩
  rw [← lintegral_map (f := ν.rnDeriv (P.map g)) (Measure.measurable_rnDeriv _ _) hg,
    Measure.lintegral_rnDeriv hac, measure_univ]

theorem prob_density (P : Measure Ω) [IsProbabilityMeasure P] {g : Ω → X} (hg : Measurable g)
    (ν : Measure X) [IsProbabilityMeasure ν] (hac : ν ≪ P.map g) :
    IsProbabilityMeasure (P.withDensity fun z => ν.rnDeriv (P.map g) (g z)) :=
  ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_density P hg ν hac]⟩

/-- The recorded lift of a tilt in one retained field has the entropy of that field. -/
theorem klDiv_density (P : Measure Ω) [IsProbabilityMeasure P] {g : Ω → X} (hg : Measurable g)
    (ν : Measure X) [IsProbabilityMeasure ν] (hac : ν ≪ P.map g) :
    klDiv (P.withDensity fun z => ν.rnDeriv (P.map g) (g z)) P = klDiv ν (P.map g) := by
  have hP : IsProbabilityMeasure (P.map g) :=
    ⟨by rw [Measure.map_apply hg MeasurableSet.univ]; simp⟩
  have hm : Measurable fun z => ν.rnDeriv (P.map g) (g z) :=
    (Measure.measurable_rnDeriv _ _).comp hg
  have := prob_density P hg ν hac
  rw [klDiv_eq_lintegral_klFun_of_ac hac,
    klDiv_eq_lintegral_klFun_of_ac (withDensity_absolutelyContinuous _ _),
    lintegral_map (by
      have := Measure.measurable_rnDeriv ν (P.map g)
      have h2 := measurable_klFun
      fun_prop) hg]
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.rnDeriv_withDensity P hm] with z hz
  rw [hz]

theorem bind_le (m : Measure X) (f : X → Measure Ω) (S : Set Ω) (hS : MeasurableSet S)
    (hm : AEMeasurable f m)
    (e : ℝ≥0∞) (hmass : m.bind f Set.univ = 1) (h1 : ∀ᵐ x ∂m, f x Set.univ = 1)
    (hf : ∀ᵐ x ∂m, f x S ≤ e) : m.bind f S ≤ e := by
  rw [Measure.bind_apply MeasurableSet.univ hm, lintegral_congr_ae h1] at hmass
  rw [Measure.bind_apply hS hm]
  calc ∫⁻ x, f x S ∂m ≤ ∫⁻ _, e ∂m := lintegral_mono_ae hf
    _ = e * ∫⁻ _, 1 ∂m := by simp
    _ = e := by rw [hmass, mul_one]

/-- The joint reverse law depends measurably on the retained state. -/
theorem measurable_joint {r Γ Z : Type*} [MeasurableSpace r] [MeasurableSpace Γ]
    (h : HistoryWeights r Γ Z) [IsFiniteMeasure h.reference]
    (hw : Measurable (Function.uncurry h.weight)) : Measurable h.joint := by
  have hZ : Measurable h.Z := by
    have : StronglyMeasurable fun z => ∫ γ, h.weight z γ ∂h.reference :=
      hw.stronglyMeasurable.integral_prod_right
    exact this.measurable
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  have key : ∀ z, h.joint z A = ∫⁻ γ, A.indicator
      (fun p : r × Γ => ENNReal.ofReal (h.weight p.1 p.2 / h.Z p.1)) (z, γ) ∂h.reference := by
    intro z
    have hz : Measurable fun γ : Γ => (z, γ) := measurable_prodMk_left
    unfold HistoryWeights.joint HistoryWeights.law
    rw [Measure.map_apply hz hA, withDensity_apply _ (hz hA), ← lintegral_indicator (hz hA)]
    rfl
  simp_rw [key]
  refine Measurable.lintegral_prod_right' (f := A.indicator
      (fun p : r × Γ => ENNReal.ofReal (h.weight p.1 p.2 / h.Z p.1))) ?_
  exact ((hw.div (hZ.comp measurable_fst)).ennreal_ofReal).indicator hA

theorem sigma_shape_measurable {ι : Type*} {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
    (p : ι → Prop) : MeasurableSet {g : Σ i, β i | p g.1} := by
  refine MeasurableSpace.measurableSet_iInf.mpr fun i => ?_
  change MeasurableSet {y : β i | p i}
  exact MeasurableSet.const _
end abstractPart

/-- One reverse step: the failure bound for the histories passes to the actual joint kernel. -/
theorem reverseJoint_fail {n : ℕ} (g : Grid) [LinearOrder g.TestLabel]
    (d : Hist.StepData g.X g.Y g.Y g.TestLabel n) (φ : ℝ → ℝ) (t : Tests) (b : ℝ)
    (U : Config g.X n → ℝ) (S : Config g.Y n → Config g.X n) (V : Config g.Y n)
    (hopen : IsOpen d.chart) (hchart : d.chart = {r | r.1 ∈ chart t.τ})
    (hfin : IsFiniteMeasure (d.weights ∅).reference)
    (hw : Measurable (Function.uncurry (d.weights ∅).weight))
    (hprob : ∀ z ∈ d.chart, IsProbabilityMeasure (d.π ∅ z)) (T : Finset g.TestLabel)
    (hmeas : MeasurableSet {γ : d.Collection | T ⊆ failedLabels d γ}) (e : ℝ≥0∞)
    (hfail : ∀ z ∈ d.chart, (d.π ∅ z) {γ | T ⊆ failedLabels d γ} ≤ e)
    (hmass : g.reverseJoint φ t b U S (d.weights ∅) V Set.univ = 1) :
    g.reverseJoint φ t b U S (d.weights ∅) V {z | T ⊆ failedLabels d z.2} ≤ e := by
  have hc : MeasurableSet (chart t.τ : Set (Config g.X n)) := by
    have : (chart t.τ : Set (Config g.X n)) = (fun q => (q, V)) ⁻¹' d.chart := by
      rw [hchart]; rfl
    rw [this]
    exact (hopen.preimage (by fun_prop)).measurableSet
  have hae : ∀ᵐ q ∂g.conditionalFine φ t b U S (d.weights ∅).Z V, (q, V) ∈ d.chart := by
    have h1 : g.conditionalFine φ t b U S (d.weights ∅).Z V ≪
        (productUnif g.X n).restrict (chart t.τ) := withDensity_absolutelyContinuous _ _
    filter_upwards [h1.ae_le (ae_restrict_mem hc)] with q hq
    rw [hchart]; exact hq
  have hjoint : ∀ q, ∀ A : Set d.Collection, MeasurableSet A →
      (d.weights ∅).joint (q, V) {z | z.2 ∈ A} = d.π ∅ (q, V) A := by
    intro q A hA
    unfold HistoryWeights.joint
    have hs : MeasurableSet {z : Hist.State g.X g.Y n × d.Collection | z.2 ∈ A} :=
      measurable_snd hA
    have hf : Measurable fun γ : d.Collection => ((q, V), γ) := measurable_prodMk_left
    exact Measure.map_apply hf hs
  have hset : MeasurableSet {z : Hist.State g.X g.Y n × d.Collection |
      T ⊆ failedLabels d z.2} := measurable_snd hmeas
  have hK : Measurable fun q => (d.weights ∅).joint (q, V) :=
    (measurable_joint (d.weights ∅) hw).comp measurable_prodMk_right
  refine bind_le _ _ _ hset hK.aemeasurable e hmass ?_ ?_
  · filter_upwards [hae] with q hq
    have := hprob _ hq
    have h := hjoint q Set.univ MeasurableSet.univ
    simpa using h.trans measure_univ
  · filter_upwards [hae] with q hq
    exact (hjoint q _ hmeas).le.trans (hfail _ hq)

/-- The hypotheses of `TiltOneFail` for one step of the chain. The rates and the balance are
those of Hist, the integral bound comes from the word sum at a moved block of the label. -/
theorem historyFail (h1 : TiltOneFail.Stmt) (hn : HistoryNormalisation.Stmt)
    (hb : HistoryInsertionBalance.Stmt) (hr : HistoryBirthRates.Stmt) (hw : HistoryWordSum.Stmt)
    (n : ℕ) (hn3 : 3 ≤ n) (α : ℝ) (hα : 0 < α) (C : ℝ) (P : ℕ)
    (c₀ cPath : ℝ) (sStar : ℕ) (hC : 1 ≤ C) (hc₀ : 0 < c₀) (hcP : 0 < cPath) :
    ∃ c b₀ : ℝ, 0 < c ∧ 1 ≤ b₀ ∧ ∀ R : ℕ, 3 ≤ R → ∀ [NeZero R],
    ∀ (X Y J : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
      [Fintype J] [LinearOrder J],
    ∀ d : Hist.StepData X Y (Site R R) J n, b₀ ≤ d.b →
      Hist.RuleProperties d C P c₀ cPath → Hist.RuleSmooth d C P →
      Hist.Incoming d C P α sStar → ∀ r ∈ d.chart, ∀ T : Finset J,
      IsProbabilityMeasure (d.π ∅ r) ∧
      MeasurableSet {γ : d.Collection | T ⊆ failedLabels d γ} ∧
      (d.π ∅ r) {γ | T ⊆ failedLabels d γ} ≤
        ENNReal.ofReal (Real.exp (-c*d.b*T.card)) := by
  obtain ⟨B₁, c, b₁, hB₁, hc, hb₁, hr⟩ := hr n hn3 α hα C P c₀ cPath sStar hC hc₀ hcP
  obtain ⟨B₂, b₂, hB₂, hb₂, hw⟩ := hw n hn3 C P c₀ cPath hC hc₀ hcP 0 c le_rfl hc
  refine ⟨c, max b₁ (max b₂ (2*B₂/c)), hc, hb₁.trans (le_max_left _ _), ?_⟩
  intro R hR _ X Y J _ _ _ _ _ _ d hbd hp hs hi r hrc T
  have hd1 : b₁ ≤ d.b := (le_max_left _ _).trans hbd
  have hd2 : b₂ ≤ d.b := (le_max_left _ _).trans ((le_max_right _ _).trans hbd)
  have hd3 : 2*B₂/c ≤ d.b := (le_max_right _ _).trans ((le_max_right _ _).trans hbd)
  have hdb : 0 < d.b := by linarith
  obtain ⟨_, _, _, _, _, hcharts⟩ := hn n hn3 C P c₀ cPath hC hc₀ hcP R hR X Y J d hp hs ∅
    MeasurableSet.empty
  obtain ⟨_, _, hprob, _⟩ := hcharts r hrc
  refine ⟨hprob, ?_⟩
  have hsum : ∀ j : J, ∫⁻ g in {g : d.Word | j ∈ g.1.failures},
      ENNReal.ofReal (Real.exp (-c*d.b*g.1.count))
        ∂Hist.historyReference (rules := d.rules) (budget := d.budget) d.cap ≤ 1 := by
    intro j
    obtain ⟨x, hx⟩ := (hp.moving j).1
    have hx' : x ∈ (d.rules j).patch := (hp.locality j).1 hx
    have hsub : {g : d.Word | j ∈ g.1.failures} ∩ {g | g.IsHistory d.cap} ⊆
        {g : d.Word | x ∈ g.sites} := by
      rintro g ⟨hg, hh⟩
      refine Finset.mem_biUnion.mpr ⟨j, ?_, hx'⟩
      rw [hh.2.2.1]
      classical
      exact Finset.mem_biUnion.mpr ⟨j, hg, by unfold Hist.neighbours; simp⟩
    have hshape : ∀ p : Hist.Shape J d.budget → Prop, MeasurableSet {g : d.Word | p g.1} := by
      intro p
      exact sigma_shape_measurable p
    have hle : (Hist.historyReference (rules := d.rules) (budget := d.budget) d.cap).restrict
        {g : d.Word | j ∈ g.1.failures} ≤
        (Hist.historyReference (rules := d.rules) (budget := d.budget) d.cap).restrict
          {g : d.Word | x ∈ g.sites} := by
      have h2 : MeasurableSet {g : d.Word | x ∈ g.sites} :=
        hshape fun s => x ∈ s.1.biUnion fun j => (d.rules j).patch
      unfold Hist.historyReference
      rw [Measure.restrict_restrict (hshape fun s => j ∈ s.failures),
        Measure.restrict_restrict h2]
      refine Measure.restrict_mono ?_ le_rfl
      intro g hg
      exact ⟨hsub hg, hg.2⟩
    refine (lintegral_mono' hle le_rfl).trans ?_
    have h := hw R hR X Y J d hd2 hp hs x
    simp only [zero_mul, add_zero] at h
    refine h.trans ?_
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    have h3 : 2*B₂ ≤ d.b*c := (div_le_iff₀ hc).mp hd3
    have h4 : B₂ ≤ Real.exp (c*d.b/2) := by
      have := Real.add_one_le_exp (c*d.b/2)
      nlinarith
    calc B₂ * Real.exp (-c*d.b/2) ≤ Real.exp (c*d.b/2) * Real.exp (-c*d.b/2) :=
          mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp; ring
  refine h1 X Y J n R hR d r hrc c hc hdb hprob
    (fun γ g => (hr R hR X Y J d hd1 hp hs hi ∅ MeasurableSet.empty r hrc).1 γ g) hsum ?_ T
  intro F hF
  refine Eq.trans ?_
    (hb n hn3 C P c₀ cPath hC hc₀ hcP R hR X Y J d hp hs ∅ MeasurableSet.empty r hrc F hF)
  refine lintegral_congr fun γ => Finset.sum_congr rfl fun j _ => ?_
  cases γ j <;> rfl


noncomputable section
variable {s : Schedule} {hs : s.Valid}

/-- The conclusion of `historyFail` at fixed constants. -/
def FailBound (n : ℕ) (α C : ℝ) (P : ℕ) (c₀ cPath : ℝ) (sStar : ℕ) (c b₀ : ℝ) : Prop :=
  ∀ R : ℕ, 3 ≤ R → ∀ [NeZero R],
    ∀ (X Y J : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
      [Fintype J] [LinearOrder J],
    ∀ d : Hist.StepData X Y (Site R R) J n, b₀ ≤ d.b →
      Hist.RuleProperties d C P c₀ cPath → Hist.RuleSmooth d C P →
      Hist.Incoming d C P α sStar → ∀ r ∈ d.chart, ∀ T : Finset J,
      IsProbabilityMeasure (d.π ∅ r) ∧
      MeasurableSet {γ : d.Collection | T ⊆ failedLabels d γ} ∧
      (d.π ∅ r) {γ | T ⊆ failedLabels d γ} ≤
        ENNReal.ofReal (Real.exp (-c*d.b*T.card))

theorem chart_nonempty {n R : ℕ} (hn : 3 ≤ n) {τ : ℝ} (hτ : 0 < τ) :
    (chart τ : Set (Config (Site R R) n)).Nonempty := by
  let e : Amb n := EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℝ)
  have he : e ∈ Metric.sphere (0 : Amb n) 1 := by simp [e]
  exact ⟨fun _ => ⟨e, he⟩, fun b => by simpa [chord] using hτ⟩

/-- Failure events of one record are measurable. -/
theorem record_measurable (r : Cal.Rules) (hr : r.Valid)
    {D : Chain s hs} (E : Cal.Reference D true) (hE : E.Valid r)
    (α : ℝ) (sStar : ℕ) (c b₀ : ℝ)
    (hF : FailBound s.n α r.Cmove r.Pmove r.cDrop r.cPath sStar c b₀)
    (hb : ∀ i : Fin s.J, b₀ ≤ D.b i.val)
    (hI : StepsIncoming D r.Cmove r.Pmove α sStar) (i : Fin s.J)
    (T : Finset (s.grid hs true i).TestLabel) :
    MeasurableSet {y : Record D i | letI := (D.steps true i).order
      T ⊆ failedLabels (D.steps true i).data y.2} := by
  have hCI := hE.1
  have hsn : 3 ≤ s.n := by rw [hCI.1]; exact hr.1
  let := (D.steps true i).order
  obtain ⟨hprop, hsmooth, hstep, _, hdb, _⟩ := (hCI.2.2.2.2.2.2.1 true).2.2.1 i
  have hR : 3 ≤ (s.grid hs true i).coarse := (hCI.2.2.2.2.2.2.2.2.1 true i).1.1
  have hchart := hstep.2.2.2.1
  obtain ⟨z, hz⟩ := chart_nonempty (n := s.n) (R := (s.grid hs true i).fine) hsn
    (hr.2.2.2.2.1.2.2.2.2.1)
  exact measurable_snd (hF _ hR _ _ _ (D.steps true i).data (by rw [hdb]; exact hb i) hprop
    hsmooth (hI i) (z, fun _ => z 0) (by rw [hchart]; exact hz) T).2.1

/-- One level of the recorded run, conditionally on everything coarser. -/
theorem recorded_step (hn : HistoryNormalisation.Stmt) (r : Cal.Rules) (hr : r.Valid)
    {D : Chain s hs} (E : Cal.Reference D true) (hE : E.Valid r)
    (α : ℝ) (sStar : ℕ) (c b₀ : ℝ)
    (hF : FailBound s.n α r.Cmove r.Pmove r.cDrop r.cPath sStar c b₀)
    (hb : ∀ i : Fin s.J, b₀ ≤ D.b i.val)
    (hI : StepsIncoming D r.Cmove r.Pmove α sStar)
    (P : Measure (RecordedRun D)) (hP : IsRecorded r E P) (i : Fin s.J)
    (T : Finset (s.grid hs true i).TestLabel) (G : Set (Coarser D i)) (hG : MeasurableSet G) :
    MeasurableSet {z : RecordedRun D | T ⊆ runFailures D i z} ∧
    P {z | coarserRead D i z ∈ G ∧ T ⊆ runFailures D i z} ≤
      ENNReal.ofReal (Real.exp (-c*D.b i.val*T.card)) * P {z | coarserRead D i z ∈ G} := by
  obtain ⟨hPp, hPE, hrec⟩ := hP
  obtain ⟨K, hKm, hK, _, ⟨hm, hjoint⟩, _⟩ := hrec i
  have hCI := hE.1
  have hsn : 3 ≤ s.n := by rw [hCI.1]; exact hr.1
  let := (D.steps true i).order
  obtain ⟨hprop, hsmooth, hstep, _, hdb, _⟩ := (hCI.2.2.2.2.2.2.1 true).2.2.1 i
  have hR : 3 ≤ (s.grid hs true i).coarse := (hCI.2.2.2.2.2.2.2.2.1 true i).1.1
  have hchart := hstep.2.2.2.1
  have hτ : 0 < r.t.τ := hr.2.2.2.2.1.2.2.2.2.1
  have hbd : ∀ z ∈ (D.steps true i).data.chart, ∀ T, _ := fun z hz T =>
    hF _ hR _ _ _ (D.steps true i).data (by rw [hdb]; exact hb i) hprop hsmooth (hI i) z hz T
  have hmeas : MeasurableSet {γ : (D.steps true i).data.Collection |
      T ⊆ failedLabels (D.steps true i).data γ} := by
    obtain ⟨z, hz⟩ := chart_nonempty (n := s.n) (R := (s.grid hs true i).fine) hsn hτ
    exact (hbd (z, fun _ => z 0) (by rw [hchart]; exact hz) T).2.1
  have hB : MeasurableSet {y : Record D i | T ⊆ failedLabels (D.steps true i).data y.2} :=
    measurable_snd hmeas
  have hcr : Measurable (coarserRead D i) := by
    unfold coarserRead Cal.Run.v; fun_prop
  have hzi : Measurable fun z : RecordedRun D => z.2 i := by fun_prop
  refine ⟨hzi hB, ?_⟩
  obtain ⟨hfin, _, hw, _⟩ := hn s.n hsn r.Cmove r.Pmove r.cDrop r.cPath hprop.positive.1
    hprop.positive.2.2.1 hprop.positive.2.2.2 _ hR _ _ _ (D.steps true i).data hprop hsmooth ∅
    MeasurableSet.empty
  have hsupp : ∀ᵐ y ∂P.map (coarserRead D i),
      coarseInput D i y ∈ Cal.levelSupport D r.t true i.succ := by
    have hcl : MeasurableSet (Cal.levelSupport D r.t true i.succ) := by
      unfold Cal.levelSupport; exact isClosed_closure.measurableSet
    rw [ae_map_iff hcr.aemeasurable (hm hcl)]
    have h0 := hE.2.2.2.2.2.2.2.2.1 i.succ
    have hv : Measurable (Cal.Run.v (ref := true) i.succ) := by unfold Cal.Run.v; fun_prop
    rw [← hPE, Measure.map_map hv measurable_fst,
      Measure.map_apply (hv.comp measurable_fst) hcl.compl] at h0
    exact h0
  have hker : ∀ᵐ y ∂P.map (coarserRead D i), (K.comap (coarseInput D i) hm) y
      {y : Record D i | T ⊆ failedLabels (D.steps true i).data y.2} ≤
        ENNReal.ofReal (Real.exp (-c*D.b i.val*T.card)) := by
    filter_upwards [hsupp] with y hy
    rw [Kernel.comap_apply, hK _ hy]
    refine reverseJoint_fail (s.grid hs true i) (D.steps true i).data r.φ r.t (D.b i.val) _ _ _
      hprop.domains.1 hchart hfin hw (fun z hz => (hbd z hz T).1) T hmeas _ ?_ ?_
    · intro z hz
      have := (hbd z hz T).2.2
      rwa [hdb] at this
    · rw [← hK _ hy]; exact measure_univ
  have hset : {z | coarserRead D i z ∈ G ∧ T ⊆ runFailures D i z} =
      (fun z : RecordedRun D => (coarserRead D i z, z.2 i)) ⁻¹'
        (G ×ˢ {y : Record D i | T ⊆ failedLabels (D.steps true i).data y.2}) := rfl
  have hPm : IsProbabilityMeasure (P.map (coarserRead D i)) :=
    ⟨by rw [Measure.map_apply hcr MeasurableSet.univ]; simp⟩
  rw [hset, ← Measure.map_apply (hcr.prodMk hzi) (hG.prod hB), hjoint,
    Measure.compProd_apply_prod hG hB]
  calc _ ≤ ∫⁻ _ in G, ENNReal.ofReal (Real.exp (-c*D.b i.val*T.card)) ∂P.map (coarserRead D i) :=
        lintegral_mono_ae (ae_restrict_of_ae hker)
    _ = _ := by rw [setLIntegral_const, Measure.map_apply hcr hG]; rfl

/-- The reverse iteration P2:L5560-5563 for the actual recorded reference run. -/
theorem recorded_multiFail (hm : TiltMultiFail.Stmt) (hn : HistoryNormalisation.Stmt)
    (r : Cal.Rules) (hr : r.Valid)
    {D : Chain s hs} (E : Cal.Reference D true) (hE : E.Valid r)
    (α : ℝ) (sStar : ℕ) (c b₀ : ℝ) (hc : 0 < c) (hb₀ : 0 < b₀)
    (hF : FailBound s.n α r.Cmove r.Pmove r.cDrop r.cPath sStar c b₀)
    (hb : ∀ i : Fin s.J, b₀ ≤ D.b i.val)
    (hI : StepsIncoming D r.Cmove r.Pmove α sStar)
    (P : Measure (RecordedRun D)) (hP : IsRecorded r E P) :
    (∀ i (T : Finset (s.grid hs true i).TestLabel),
      MeasurableSet {z : RecordedRun D | T ⊆ runFailures D i z}) ∧
    ∀ T : ∀ i : Fin s.J, Finset (s.grid hs true i).TestLabel,
      P (prescribed D T) ≤ ENNReal.ofReal (Real.exp (-c * ∑ i, D.b i.val*(T i).card)) := by
  have hstep := recorded_step hn r hr E hE α sStar c b₀ hF hb hI P hP
  have hPp := hP.1
  have hmeas : ∀ i (T : Finset (s.grid hs true i).TestLabel),
      MeasurableSet {z : RecordedRun D | T ⊆ runFailures D i z} := fun i T =>
    (hstep i T Set.univ MeasurableSet.univ).1
  refine ⟨hmeas, fun T => ?_⟩
  classical
  refine hm (RecordedRun D) (Fin s.J) (fun i => (s.grid hs true i).TestLabel) P
    (fun i => runFailures D i) (fun i => D.b i.val) c hc (fun i => hb₀.trans_le (hb i))
    hmeas ?_ T
  intro T i
  let G : Set (Coarser D i) := {y | ∀ k : {k : Fin s.J // i < k},
    letI := (D.steps true k.val).order
    T k.val ⊆ failedLabels (D.steps true k.val).data (y.2 k).2}
  have hG : MeasurableSet G := by
    have : G = ⋂ k : {k : Fin s.J // i < k}, (fun y : Coarser D i => y.2 k) ⁻¹'
        {y : Record D k.val | letI := (D.steps true k.val).order
          T k.val ⊆ failedLabels (D.steps true k.val).data y.2} := by
      ext y; simp [G]
    rw [this]
    refine MeasurableSet.iInter fun k => ?_
    refine (?_ : Measurable fun y : Coarser D i => y.2 k) (record_measurable r hr E hE α sStar c b₀
        hF hb hI k.val _)
    fun_prop
  have h1 : {z : RecordedRun D | ∀ k, i ≤ k → T k ⊆ runFailures D k z} =
      {z | coarserRead D i z ∈ G ∧ T i ⊆ runFailures D i z} := by
    ext z
    constructor
    · exact fun h => ⟨fun k => h k.val k.2.le, h i le_rfl⟩
    · rintro ⟨h, h'⟩ k hk
      rcases hk.eq_or_lt with rfl | hk
      · exact h'
      · exact h ⟨k, hk⟩
  have h2 : {z : RecordedRun D | ∀ k, i < k → T k ⊆ runFailures D k z} =
      {z | coarserRead D i z ∈ G} := by
    ext z
    exact ⟨fun h k => h k.val k.2, fun h k hk => h ⟨k, hk⟩⟩
  rw [h1, h2]
  exact (hstep i (T i) G hG).2
theorem measurable_v (i : Fin (s.J+1)) : Measurable (Cal.Run.v (ref := true) (s := s) i) := by
  unfold Cal.Run.v; fun_prop

/-- The spins of the recorded lift have the law `U_i`. -/
theorem recordedLift_fst (r : Cal.Rules) {D : Chain s hs} (E : Cal.Reference D true)
    (hE : E.Valid r) (P : Measure (RecordedRun D)) (hP : IsRecorded r E P) (i : Fin (s.J+1))
    (T : Measure (Cal.Run s true)) (hac : (E.T0 T).map (Cal.Run.v i) ≪ E.P.map (Cal.Run.v i))
    [IsProbabilityMeasure ((E.T0 T).map (Cal.Run.v i))] :
    (recordedLift E P i T).map Prod.fst = E.Uk i T := by
  obtain ⟨hP1, _, _, _, _, _, hG, _⟩ := hE.2.2.2.1
  have hGi := hG i
  have hlaw := hE.2.2.2.2.2.1.2.2.1 i
  have hv := measurable_v (s := s) i
  set m := E.P.map (Cal.Run.v i) with hm
  set ν := (E.T0 T).map (Cal.Run.v i) with hν
  have hmP : IsProbabilityMeasure m := ⟨by rw [hm, Measure.map_apply hv MeasurableSet.univ]; simp⟩
  have hρ : Measurable (ν.rnDeriv m) := Measure.measurable_rnDeriv _ _
  have hνd : ν = m.withDensity (ν.rnDeriv m) := (Measure.withDensity_rnDeriv_eq _ _ hac).symm
  ext A hA
  have h1 : (recordedLift E P i T).map Prod.fst A =
      ∫⁻ z in A, ν.rnDeriv m (z.v i) ∂E.P := by
    unfold recordedLift
    rw [Measure.map_apply measurable_fst hA, withDensity_apply _ (measurable_fst hA)]
    change _ = ∫⁻ z in A, (ν.rnDeriv m ∘ Cal.Run.v i) z ∂E.P
    have h0 := setLIntegral_map (μ := P) hA (hρ.comp hv) measurable_fst
    rw [hP.2.1] at h0
    rw [h0]
    rfl
  have h2 : E.Uk i T A = ∫⁻ v, E.givenV i v A ∂ν := by
    unfold Cal.Reference.Uk Cal.Reference.restart
    rw [Measure.bind_apply hA (Kernel.aemeasurable _)]
  have hF : Measurable fun p : Cal.Level s true i × Cal.Run s true =>
      ν.rnDeriv m p.1 * A.indicator 1 p.2 :=
    (hρ.comp measurable_fst).mul ((measurable_one.indicator hA).comp measurable_snd)
  have h3 := congrArg (fun κ => ∫⁻ p, ν.rnDeriv m p.1 * A.indicator 1 p.2 ∂κ) hlaw
  rw [lintegral_map hF (hv.prodMk measurable_id'), Measure.lintegral_compProd hF] at h3
  rw [h1, h2]
  nth_rw 2 [hνd]
  rw [lintegral_withDensity_eq_lintegral_mul _ hρ (Kernel.measurable_coe _ hA)]
  refine Eq.trans ?_ (h3.trans ?_)
  · rw [← lintegral_indicator hA]
    refine lintegral_congr fun z => ?_
    by_cases hz : z ∈ A <;> simp [hz]
  · refine lintegral_congr fun v => ?_
    change ∫⁻ b, ν.rnDeriv m v * A.indicator 1 b ∂(E.givenV i) v = _
    rw [lintegral_const_mul _ (measurable_one.indicator hA), lintegral_indicator_one hA]
    rfl

/-- The whole of l.tilt.fail follows from the present statements and the history bounds. -/
theorem _root_.SigmaModel.tiltFailRuns_of_parts (h1 : TiltOneFail.Stmt) (h2 : TiltMultiFail.Stmt)
    (h3 : TiltFail.Stmt)
    (hn : HistoryNormalisation.Stmt) (hb : HistoryInsertionBalance.Stmt)
    (hr : HistoryBirthRates.Stmt) (hw : HistoryWordSum.Stmt) (hT : CalTiltProjection.Stmt)
    (hI : TiltReferenceIncoming.Stmt) : TiltFailRuns.Stmt := by
  refine Tilt.calRules_mono (fun r hv hinc => ?_) hI
  have hα : 0 < r.α := by
    unfold Cal.Rules.Valid at hv
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hv
    exact h
  have hpos : 1 ≤ r.Cmove ∧ 0 < r.cDrop ∧ 0 < r.cPath := by
    unfold Cal.Rules.Valid at hv
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, h⟩ := hv
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  obtain ⟨c, b₀, hc, hb₀, hF⟩ := historyFail h1 hn hb hr hw r.n hv.1 r.α hα r.Cmove r.Pmove
    r.cDrop r.cPath r.s₀ hpos.1 hpos.2.1 hpos.2.2
  obtain ⟨H₁, hH₁, hfail⟩ := h3 c hc
  refine ⟨max b₀ H₁, c/4, hb₀.trans (le_max_left _ _), by positivity, ?_⟩
  intro s hs D hH E hE P hP i T hTp hKL A _ _ hA prescr N d hcard hdeg π hπ
  have hclock : ∀ l : Fin s.J, s.H ≤ D.b l.val := fun l =>
    hE.1.2.2.2.2.2.2.2.2.2.1.2.2.1 l.val l.isLt.le
  have hbl : ∀ l : Fin s.J, b₀ ≤ D.b l.val := fun l =>
    ((le_max_left _ _).trans hH).trans (hclock l)
  have hF' : FailBound s.n r.α r.Cmove r.Pmove r.cDrop r.cPath r.s₀ c b₀ := by
    rw [hE.1.1]; exact hF
  obtain ⟨hmeas, hmulti⟩ := recorded_multiFail h2 hn r hv E hE r.α r.s₀ c b₀ hc
    (by linarith) hF' hbl (hinc s hs D E hE) P hP
  have hPp := hP.1
  have hTac : T ≪ E.P := by
    by_contra hcon
    exact hKL (klDiv_of_not_ac hcon)
  obtain ⟨hT0, _, hT0ac, _, _, _, _, hk1, _⟩ := hT r s hs D E hE T hTp hTac i
  have hEp : IsProbabilityMeasure E.P := hE.2.2.2.1.1
  have hvi := measurable_v (s := s) i
  have hνp : IsProbabilityMeasure ((E.T0 T).map (Cal.Run.v i)) :=
    ⟨by rw [Measure.map_apply hvi MeasurableSet.univ]; simp⟩
  have hac := hT0ac.map hvi
  have hg : Measurable fun z : RecordedRun D => z.1.v i := hvi.comp measurable_fst
  have hPv : E.P.map (Cal.Run.v i) = P.map fun z : RecordedRun D => z.1.v i := by
    rw [← hP.2.1, Measure.map_map hvi measurable_fst]; rfl
  have hlift : recordedLift E P i T = P.withDensity fun z =>
      ((E.T0 T).map (Cal.Run.v i)).rnDeriv (P.map fun z : RecordedRun D => z.1.v i)
        (z.1.v i) := by
    unfold recordedLift; rw [hPv]
  have hac' := hac
  rw [hPv] at hac'
  have hLp : IsProbabilityMeasure (recordedLift E P i T) := by
    rw [hlift]; exact prob_density P hg _ hac'
  have hrf : Measurable (recordsFrom D i) := by unfold recordsFrom; fun_prop
  have hKLle : klDiv ((recordedLift E P i T).map (recordsFrom D i)) (P.map (recordsFrom D i)) ≤
      klDiv T E.P := by
    refine (klDiv_map_le _ _ hrf).trans ?_
    rw [hlift, klDiv_density P hg _ hac', ← hPv]
    exact (klDiv_map_le _ _ hvi).trans hk1
  have hp1 : IsProbabilityMeasure ((recordedLift E P i T).map (recordsFrom D i)) :=
    ⟨by rw [Measure.map_apply hrf MeasurableSet.univ]; simp⟩
  have hp2 : IsProbabilityMeasure (P.map (recordsFrom D i)) :=
    ⟨by rw [Measure.map_apply hrf MeasurableSet.univ]; simp⟩
  have hms : ∀ (l : {l : Fin s.J // i ≤ l.castSucc})
      (S : Finset (s.grid hs true l.val).TestLabel),
      MeasurableSet {z : RecordsFrom D i | S ⊆ recordFailures D l.val (z l)} := by
    intro l S
    have := record_measurable r hv E hE r.α r.s₀ c b₀ hF' hbl (hinc s hs D E hE) l.val S
    have hl : Measurable fun z : RecordsFrom D i => z l := measurable_pi_apply l
    exact hl this
  have hprob : ∀ S : ∀ l : {l : Fin s.J // i ≤ l.castSucc},
      Finset (s.grid hs true l.val).TestLabel,
      (P.map (recordsFrom D i)) {z | ∀ l, S l ⊆ recordFailures D l.val (z l)} ≤
        ENNReal.ofReal (Real.exp (-c * ∑ l, D.b l.val.val*(S l).card)) := by
    intro S
    have hset : MeasurableSet {z : RecordsFrom D i | ∀ l, S l ⊆ recordFailures D l.val (z l)} := by
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun l => hms l (S l)
    rw [Measure.map_apply hrf hset]
    let S' : ∀ l : Fin s.J, Finset (s.grid hs true l).TestLabel := fun l =>
      if h : i ≤ l.castSucc then S ⟨l, h⟩ else ∅
    have h5 : recordsFrom D i ⁻¹' {z | ∀ l, S l ⊆ recordFailures D l.val (z l)} ⊆
        prescribed D S' := by
      intro z hz l
      by_cases h : i ≤ l.castSucc
      · simp only [S', h, dite_true]; exact hz ⟨l, h⟩
      · simp [S', h]
    refine (measure_mono h5).trans ((hmulti S').trans (le_of_eq ?_))
    congr 3
    rw [← Fintype.sum_subtype_add_sum_subtype (fun l : Fin s.J => i ≤ l.castSucc)
      (fun l => D.b l.val*((S' l).card : ℝ))]
    have e1 : ∑ l : {l : Fin s.J // ¬ i ≤ l.castSucc}, D.b l.val.val*((S' l.val).card : ℝ) = 0 :=
      Finset.sum_eq_zero fun l _ => by simp [S', l.2]
    rw [e1, add_zero]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp [S', l.2]
  have hfin := hfail (RecordsFrom D i) {l : Fin s.J // i ≤ l.castSucc} A
    (fun l => (s.grid hs true l.val).TestLabel) (P.map (recordsFrom D i))
    ((recordedLift E P i T).map (recordsFrom D i))
    (fun l z => recordFailures D l.val (z l)) (fun l => D.b l.val.val)
    (fun l => ((le_max_right _ _).trans hH).trans (hclock l.val)) hA
    (ne_top_of_le_ne_top hKL hKLle) hms hprob prescr N d hcard hdeg π hπ
  refine hfin.trans ?_
  have hreal := ENNReal.toReal_mono hKL hKLle
  gcongr

end
end SigmaModel.Tilt.FailAsm
