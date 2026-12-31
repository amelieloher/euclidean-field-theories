module

public import SigmaModel.Statements.Bg.Sphere.Basic
public import SigmaModel.Statements.Hist.Law
public import SigmaModel.Proofs.Hist.PartitionSmooth.Factors
public import SigmaModel.Proofs.Hist.InverseSupport.Main
public import SigmaModel.Proofs.Hist.Normalisation.Proof
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Smoothness of the history average of a smooth test on the whole chart

Used for `GradHistoryBlock` (P2:L3529–3551). `HistoryPartitionSmooth` states the smoothness of
the reverse expectation on the output domain, for tests which are smooth near the input support.
For a test which is smooth on the whole ambient space it holds on the whole chart.

The local jet bounds of the weights (`uniformJets_density`, `uniformJets_weight`,
`contDiffOn_weighted` and their helpers) are copied from
`SigmaModel/Proofs/Hist/PartitionSmooth/Proof.lean` of this repository, where they are private.
-/

public section

open MeasureTheory Set Filter SigmaModel.Compact SigmaModel.Hist
open scoped ENNReal Topology

namespace SigmaModel.GradHistoryBlock

open LiftFlatScore HistoryPartitionSmooth

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  (d : StepData X Y (Site R R) J n) {C : ℝ} {P : ℕ} {c₀ cPath : ℝ}

omit [DecidableEq X] [DecidableEq Y] in
/-- Uniform jets at unit points give uniform jets near every point with nonzero spins. -/
private theorem uniformJets_near {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ι → State X Y n → E}
    (hg : UniformJets (fun _ => unitPoints X Y n) (fun i => lift (g i)))
    {v₀ : X ⊕ Y → Amb n} (hv₀ : v₀ ∈ nonzero X Y n) :
    ∃ O : Set (X ⊕ Y → Amb n), IsOpen O ∧ v₀ ∈ O ∧ O ⊆ nonzero X Y n ∧
      UniformJets (fun _ => O) (fun i => lift (g i)) := by
  obtain ⟨ε, hε, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (isOpen_nonzero.mem_nhds hv₀)
  have hO : Metric.ball v₀ ε ⊆ nonzero X Y n := Metric.ball_subset_closedBall.trans hsub
  refine ⟨_, Metric.isOpen_ball, Metric.mem_ball_self hε, hO, ?_⟩
  have hrad : UniformJets (fun _ : ι => Metric.ball v₀ ε) (fun _ => radial) :=
    (UniformJets.of_compact (isCompact_closedBall v₀ ε)
      fun v hv _ => contDiffAt_radial (hsub hv)).mono_set fun _ => Metric.ball_subset_closedBall
  have hm : ∀ _i : ι, MapsTo radial (Metric.ball v₀ ε) (unitPoints X Y n) := fun _ v hv =>
    ⟨_, (radial_eq_amb (hO hv)).symm⟩
  refine (hg.comp hrad hm).congr fun i v hv => ?_
  filter_upwards [isOpen_nonzero.mem_nhds (hO hv)] with w hw
  exact (lift_radial _ hw).symm

omit [DecidableEq X] [DecidableEq Y] in
private theorem weight_eq (h : RuleProperties d C P c₀ cPath) (E : Set d.Word)
    {r : State X Y n} (hr : r ∈ d.chart) (γ : d.Collection)
    [Decidable (Collection.Valid d.cap γ ∧ ∀ g ∈ memberList γ, g ∉ E)] :
    d.weight E r γ =
      if Collection.Valid d.cap γ ∧ ∀ g ∈ memberList γ, g ∉ E then
        Real.exp (d.exponent r γ) * ((memberList γ).map fun g => d.localWeight g r).prod
      else 0 := by
  unfold StepData.weight
  by_cases ha : d.active E r γ
  · rw [ite_eq_left ha, ite_eq_left ⟨ha.2.1, fun g hg => (ha.2.2 g hg).1⟩]
  · rw [ite_eq_right ha]
    split_ifs with hc
    · have hz : ∃ g ∈ memberList γ, d.localWeight g r = 0 := by
        by_contra hne
        push Not at hne
        exact ha ⟨hr, hc.1, fun g hg =>
          ⟨hc.2 g hg, (localWeight_nonneg d h g r).lt_of_ne' (hne g hg)⟩⟩
      obtain ⟨g, hg, h0⟩ := hz
      rw [List.prod_eq_zero (List.mem_map.mpr ⟨g, hg, h0⟩), mul_zero]
    · rfl

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
private theorem weight_eq_zero_of_notMem (E : Set d.Word) {r : State X Y n} {γ : d.Collection}
    {g : d.Word} (hg : g ∈ memberList γ) (hr : r ∉ d.closedSupport g) :
    d.weight E r γ = 0 := by
  unfold StepData.weight
  refine ite_eq_right fun ha => hr ?_
  exact subset_closure (ha.2.2 g hg).2

/-- The exponential factor times the product of local weights, on the supports. -/
private theorem uniformJets_density (h : RuleProperties d C P c₀ cPath) (hs : RuleSmooth d C P)
    {K K' : Set (State X Y n)} (hK : IsCompact K) (hKc : K ⊆ d.chart) (hK' : IsCompact K')
    (hK'c : K' ⊆ d.chart)
    (hundo : ∀ r ∈ K, ∀ γ : d.Collection, Collection.Valid d.cap γ →
      (∀ g ∈ memberList γ, r ∈ d.closedSupport g) → Collection.undo γ r ∈ K') :
    UniformJets
      (fun γ : d.Collection => amb '' {r | r ∈ K ∧ Collection.Valid d.cap γ ∧
        ∀ g ∈ memberList γ, r ∈ d.closedSupport g})
      (fun γ => lift (fun r => Real.exp (d.exponent r γ) *
        ((memberList γ).map fun g => d.localWeight g r).prod)) := by
  set S : d.Collection → Set (X ⊕ Y → Amb n) := fun γ =>
    amb '' {r | r ∈ K ∧ Collection.Valid d.cap γ ∧ ∀ g ∈ memberList γ, r ∈ d.closedSupport g}
    with hS
  have hSu (γ : d.Collection) : S γ ⊆ unitPoints X Y n := image_subset_range _ _
  have hen : ∀ L : Set (State X Y n), IsCompact L → L ⊆ d.chart →
      UniformJets (fun _ : d.Collection => amb '' L) (fun _ => lift d.energy) := by
    intro L hL hLc
    refine UniformJets.of_compact (hL.image continuous_amb) ?_
    rintro _ ⟨r, hr, rfl⟩ m
    have hmem : amb r ∈ ambientChart (splitState ⁻¹' d.chart) :=
      CompactLocalCentres.ambientChart_coe (splitState ⁻¹' d.chart) (joinState r) (hLc hr)
    exact (h.energy.2.contDiffAt ((isOpen_chartSet h.domains.1).mem_nhds hmem)).of_le
      (by exact_mod_cast le_top)
  have h1 : UniformJets S (fun γ => lift d.energy ∘ transport (Collection.undo γ)) := by
    refine (hen K' hK' hK'c).comp ((uniformJets_undo d hs).mono_set hSu) fun γ => ?_
    rintro _ ⟨r, ⟨hr, hv, hsup⟩, rfl⟩
    exact ⟨_, hundo r hr γ hv hsup, (transport_amb _ r).symm⟩
  have h2 : UniformJets S (fun _ => lift d.energy) :=
    (hen K hK hKc).mono_set fun γ => image_mono fun r hr => hr.1
  have h3 : UniformJets S (fun γ v =>
      -d.b * (lift d.energy (transport (Collection.undo γ) v) - lift d.energy v)) := by
    intro m
    obtain ⟨A, hA⟩ := h1 m
    obtain ⟨B, hB⟩ := h2 m
    exact ⟨‖-d.b‖ * (A + B), fun γ x hx => ((hA γ x hx).sub (hB γ x hx)).smul (-d.b)⟩
  refine (h3.exp.mul ((uniformJets_weights d h hs).mono_set hSu)).congr fun γ x hx => ?_
  filter_upwards [isOpen_nonzero.mem_nhds (unitPoints_subset (hSu γ hx))] with v hv
  rw [← lift_comp d.energy (Collection.undo γ) hv, lift_of_mem _ hv, lift_of_mem _ hv,
    lift_of_mem _ hv, lift_of_mem _ hv]
  rfl

/-- Near a point of the chart all jets of all weights are bounded uniformly. -/
private theorem uniformJets_weight (h : RuleProperties d C P c₀ cPath) (hs : RuleSmooth d C P)
    (hinv : ∀ K : Set (State X Y n), IsCompact K → K ⊆ d.chart →
      ∃ K' : Set (State X Y n), IsCompact K' ∧ K' ⊆ d.chart ∧
        ∀ r ∈ K, ∀ γ : d.Collection, Collection.Valid d.cap γ →
          (∀ g ∈ memberList γ, r ∈ d.closedSupport g) → Collection.undo γ r ∈ K')
    (E : Set d.Word) {v₀ : X ⊕ Y → Amb n}
    (hv₀ : v₀ ∈ ambientChart (splitState ⁻¹' d.chart)) :
    ∃ O : Set (X ⊕ Y → Amb n), IsOpen O ∧ v₀ ∈ O ∧
      UniformJets (fun _ : d.Collection => O) (fun γ => lift (fun r => d.weight E r γ)) := by
  classical
  obtain ⟨hn₀, hr₀⟩ := (mem_ambientChart_iff _ _).mp hv₀
  obtain ⟨K, hK, hmem, hKc⟩ := exists_compact_subset h.domains.1 hr₀
  obtain ⟨K', hK', hK'c, hundo⟩ := hinv K hK hKc
  set O₀ := ambientChart (splitState ⁻¹' interior K) with hO₀
  have hO₀o : IsOpen O₀ := isOpen_chartSet isOpen_interior
  have hv₀O : v₀ ∈ O₀ := (mem_ambientChart_iff _ _).mpr ⟨hn₀, hmem⟩
  have hO₀n : O₀ ⊆ nonzero X Y n := fun v hv => ((mem_ambientChart_iff _ _).mp hv).1
  obtain ⟨ε, hε, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hO₀o.mem_nhds hv₀O)
  refine ⟨Metric.ball v₀ ε, Metric.isOpen_ball, Metric.mem_ball_self hε, fun m => ?_⟩
  have hrad : UniformJets (fun _ : Unit => Metric.closedBall v₀ ε) (fun _ => radial) :=
    UniformJets.of_compact (isCompact_closedBall v₀ ε)
      fun v hv _ => contDiffAt_radial (hO₀n (hsub hv))
  obtain ⟨A, hA⟩ := hrad m
  obtain ⟨B, hB⟩ := uniformJets_density d h hs hK hKc hK' hK'c hundo m
  refine ⟨max 0 (m.factorial * B * (max 1 A) ^ m), fun γ v hv => ?_⟩
  have hvO : v ∈ O₀ := hsub (Metric.ball_subset_closedBall hv)
  obtain ⟨hn, hrK⟩ := (mem_ambientChart_iff _ _).mp hvO
  have hzero : lift (fun r => d.weight E r γ) =ᶠ[𝓝 v] (fun _ => (0 : ℝ)) →
      JetAt m (lift (fun r => d.weight E r γ)) v
        (max 0 (m.factorial * B * (max 1 A) ^ m)) := fun he =>
    ((JetAt.const m (0 : ℝ) v).congr he).mono (by rw [norm_zero]; exact le_max_left _ _)
  have hchart {w : X ⊕ Y → Amb n} (hw : w ∈ O₀) (hwn : w ∈ nonzero X Y n) :
      stateOf w hwn ∈ d.chart :=
    hKc (interior_subset ((mem_ambientChart_iff _ _).mp hw).2)
  by_cases hc : Collection.Valid d.cap γ ∧ ∀ g ∈ memberList γ, g ∉ E
  swap
  · refine hzero ?_
    filter_upwards [hO₀o.mem_nhds hvO] with w hw
    rw [lift_of_mem _ (hO₀n hw), weight_eq d h E (hchart hw (hO₀n hw)), ite_eq_right hc]
  by_cases hsup : ∀ g ∈ memberList γ, stateOf v hn ∈ d.closedSupport g
  swap
  · push Not at hsup
    obtain ⟨g, hg, hns⟩ := hsup
    refine hzero ?_
    have hopen : IsOpen (ambientChart (splitState ⁻¹' (d.closedSupport g)ᶜ)) :=
      isOpen_chartSet isClosed_closure.isOpen_compl
    filter_upwards [hopen.mem_nhds ((mem_ambientChart_iff _ _).mpr ⟨hn, hns⟩)] with w hw
    obtain ⟨hwn, hwc⟩ := (mem_ambientChart_iff _ _).mp hw
    rw [lift_of_mem _ hwn, weight_eq_zero_of_notMem d E hg hwc]
  have hmemS : radial v ∈ amb '' {r | r ∈ K ∧ Collection.Valid d.cap γ ∧
      ∀ g ∈ memberList γ, r ∈ d.closedSupport g} :=
    ⟨stateOf v hn, ⟨interior_subset hrK, hc.1, hsup⟩, (radial_eq_amb hn).symm⟩
  have hcomp := (hA () v (Metric.ball_subset_closedBall hv)).comp (hB γ _ hmemS)
  refine (hcomp.congr ?_).mono (le_max_right _ _)
  filter_upwards [hO₀o.mem_nhds hvO] with w hw
  rw [Function.comp_apply, lift_radial _ (hO₀n hw), lift_of_mem _ (hO₀n hw),
    lift_of_mem _ (hO₀n hw), weight_eq d h E (hchart hw (hO₀n hw)), ite_eq_left hc]

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
private theorem lift_mul (f g : State X Y n → ℝ) (v : X ⊕ Y → Amb n) :
    lift (fun r => f r * g r) v = lift f v * lift g v := by
  by_cases hv : v ∈ nonzero X Y n
  · simp only [lift_of_mem _ hv]
  · simp only [lift_of_notMem _ hv, mul_zero]

/-- Smoothness of the integral of the weights times a bounded smooth factor. -/
private theorem contDiffOn_weighted (h : RuleProperties d C P c₀ cPath) (hs : RuleSmooth d C P)
    (hinv : ∀ K : Set (State X Y n), IsCompact K → K ⊆ d.chart →
      ∃ K' : Set (State X Y n), IsCompact K' ∧ K' ⊆ d.chart ∧
        ∀ r ∈ K, ∀ γ : d.Collection, Collection.Valid d.cap γ →
          (∀ g ∈ memberList γ, r ∈ d.closedSupport g) → Collection.undo γ r ∈ K')
    (E : Set d.Word) [IsFiniteMeasure (d.weights E).reference]
    (hw : Measurable (Function.uncurry (d.weights E).weight))
    (g : d.Collection → State X Y n → ℝ)
    (hg : UniformJets (fun _ => unitPoints X Y n) (fun γ => lift (g γ)))
    (hgm : ∀ r, Measurable (fun γ => g γ r)) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun v => ∫ γ, lift (fun r => d.weight E r γ * g γ r) v ∂(d.weights E).reference)
      (ambientChart (splitState ⁻¹' d.chart)) := by
  have key : ∀ v₀ ∈ ambientChart (splitState ⁻¹' d.chart),
      ∃ O : Set (X ⊕ Y → Amb n), IsOpen O ∧ v₀ ∈ O ∧
        UniformJets (fun _ : d.Collection => O)
          (fun γ => lift (fun r => d.weight E r γ * g γ r)) := by
    intro v₀ hv₀
    obtain ⟨O₁, hO₁, hm₁, h₁⟩ := uniformJets_weight d h hs hinv E hv₀
    obtain ⟨O₂, hO₂, hm₂, -, h₂⟩ :=
      uniformJets_near hg ((mem_ambientChart_iff _ _).mp hv₀).1
    refine ⟨O₁ ∩ O₂, hO₁.inter hO₂, ⟨hm₁, hm₂⟩, ?_⟩
    refine ((h₁.mono_set fun _ => inter_subset_left).mul
      (h₂.mono_set fun _ => inter_subset_right)).congr fun γ v _ => ?_
    exact Eventually.of_forall fun w => lift_mul _ _ w
  intro v₀ hv₀
  obtain ⟨O, hOo, hm, hO⟩ := key v₀ hv₀
  refine (contDiffAt_infty.2 fun m => ?_).contDiffWithinAt
  obtain ⟨B, hB⟩ := hO m
  have hmeas (v : X ⊕ Y → Amb n) : AEStronglyMeasurable
      (fun γ => lift (fun r => d.weight E r γ * g γ r) v) (d.weights E).reference := by
    by_cases hv : v ∈ nonzero X Y n
    · simp only [lift_of_mem _ hv]
      have hwm : Measurable (fun γ : d.Collection => d.weight E (stateOf v hv) γ) :=
        hw.comp (measurable_const.prodMk measurable_id)
      exact (hwm.mul (hgm _)).aestronglyMeasurable
    · simp only [lift_of_notMem _ hv]
      exact aestronglyMeasurable_const
  exact (Tools.jetAt_integral_of_measurable (μ := (d.weights E).reference) (r := m)
    (f := fun v γ => lift (fun r => d.weight E r γ * g γ r) v) (B := fun _ => B) hOo hm
    (integrable_const B) (fun v _ => hmeas v)
    (Eventually.of_forall fun γ v hv => hB γ v hv)).smooth

omit [NeZero R] in
/-- A smooth function of the reconstructed fine spins has uniform jets in the collection. -/
theorem uniformJets_test (hs : RuleSmooth d C P) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : (X → Amb n) → E} (hF : ContDiff ℝ (⊤ : ℕ∞) F) :
    UniformJets (fun _ => unitPoints X Y n)
      (fun γ : d.Collection =>
        lift (fun r => F (Bg.ambientConfig (Collection.undo γ r).1))) := by
  set G : (X ⊕ Y → Amb n) → E :=
    F ∘ CompactLocalCentres.readSites (n := n) (Sum.inl : X → X ⊕ Y) with hG
  have hGs : ContDiff ℝ (⊤ : ℕ∞) G := hF.comp (ContinuousLinearMap.contDiff _)
  have h1 : UniformJets (fun _ : d.Collection => unitPoints X Y n) (fun _ => G) :=
    UniformJets.of_compact isCompact_unitPoints fun _ _ m =>
      hGs.contDiffAt.of_le (by exact_mod_cast le_top)
  refine (h1.comp (uniformJets_undo d hs) fun γ => mapsTo_transport _).congr fun γ x hx => ?_
  filter_upwards [isOpen_nonzero.mem_nhds (unitPoints_subset hx)] with v hv
  rw [Function.comp_apply, lift_of_mem _ hv, transport_of_mem _ hv]
  exact congrArg F (funext fun x => by
    rw [CompactLocalCentres.readSites_apply]
    rfl)

/-- The reverse expectation of a smooth real test is smooth on the whole chart. -/
theorem contDiffOn_average (hn : 3 ≤ n) (hR : 3 ≤ R) (h : RuleProperties d C P c₀ cPath)
    (hs : RuleSmooth d C P) {F : (X → Amb n) → ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (lift (fun r => ∫ γ, F (Bg.ambientConfig (Collection.undo γ r).1) ∂d.π ∅ r))
      (ambientChart (splitState ⁻¹' d.chart)) := by
  have hC : 1 ≤ C := h.positive.1
  have hc₀ : 0 < c₀ := h.positive.2.2.1
  have hcP : 0 < cPath := h.positive.2.2.2
  obtain ⟨-, hinv, -⟩ := HistoryInverseSupport.proof n hn C P c₀ cPath hC hc₀ hcP R hR
    X Y J d h hs
  have hN := HistoryNormalisation.proof n hn C P c₀ cPath hC hc₀ hcP R hR X Y J d h hs
    ∅ MeasurableSet.empty
  obtain ⟨hfin, -, hw, hu, hpos, hint⟩ := hN
  have := hfin
  have hgm (r : State X Y n) : Measurable
      (fun γ : d.Collection => F (Bg.ambientConfig (Collection.undo γ r).1)) := by
    have h1 : Measurable (fun γ : d.Collection => (Collection.undo γ r).1) :=
      hu.comp (measurable_const.prodMk measurable_id)
    have h2 : Continuous fun q : Config X n => F (Bg.ambientConfig q) :=
      hF.continuous.comp
        (continuous_pi fun x => continuous_subtype_val.comp (continuous_apply x))
    exact h2.measurable.comp h1
  have hnum := contDiffOn_weighted d h hs hinv ∅ hw _ (uniformJets_test d hs hF) hgm
  have hone : UniformJets (fun _ => unitPoints X Y n)
      (fun _ : d.Collection => lift (fun _ : State X Y n => (1 : ℝ))) :=
    (uniformJets_prim d h hs).reindex (fun _ : d.Collection => Sum.inl ())
  have hden := contDiffOn_weighted d h hs hinv ∅ hw (fun _ _ => 1) hone
    (fun _ => measurable_const)
  have hZlift (v : X ⊕ Y → Amb n) : lift (d.Z ∅) v =
      ∫ γ, lift (fun r => d.weight ∅ r γ * 1) v ∂(d.weights ∅).reference := by
    by_cases hv : v ∈ nonzero X Y n
    · simp only [lift_of_mem _ hv, mul_one]
      rfl
    · simp only [lift_of_notMem _ hv, integral_zero]
  have hZpos : ∀ v ∈ ambientChart (splitState ⁻¹' d.chart),
      (∫ γ, lift (fun r => d.weight ∅ r γ * 1) v ∂(d.weights ∅).reference) ≠ 0 := by
    intro v hv
    obtain ⟨hvn, hr⟩ := (mem_ambientChart_iff _ _).mp hv
    rw [← hZlift, lift_of_mem _ hvn]
    exact (lt_of_lt_of_le zero_lt_one (hint _ hr).2.1).ne'
  refine (hnum.div hden hZpos).congr fun v hv => ?_
  obtain ⟨hvn, hr⟩ := (mem_ambientChart_iff _ _).mp hv
  simp only [Pi.div_apply]
  rw [← hZlift]
  simp only [lift_of_mem _ hvn]
  set r := stateOf v hvn with hrdef
  have hwm : Measurable (fun γ : d.Collection => d.weight ∅ r γ) :=
    hw.comp (measurable_const.prodMk measurable_id)
  change ∫ γ, F (Bg.ambientConfig (Collection.undo γ r).1) ∂((d.weights ∅).reference.withDensity
    fun γ => ENNReal.ofReal (d.weight ∅ r γ / d.Z ∅ r)) = _
  rw [integral_withDensity_eq_integral_toReal_smul (hwm.div_const _).ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_div]
  refine integral_congr_ae (Eventually.of_forall fun γ => ?_)
  have h0 : 0 ≤ d.weight ∅ r γ / d.Z ∅ r :=
    div_nonneg (hpos r hr γ) (zero_le_one.trans (hint r hr).2.1)
  simp only [ENNReal.toReal_ofReal h0, smul_eq_mul]
  rw [div_mul_eq_mul_div]

end SigmaModel.GradHistoryBlock

end
