module

public import SigmaModel.Statements.Hist.Trial
public import SigmaModel.Proofs.Hist.Normalisation.Proof
public import SigmaModel.Proofs.Hist.Trial.Core

/-!
# HistoryTrialPartition and HistoryTrialTests (P2:L1815, L1847–1857, L1878)

The partition integral and the conditional tests are integrals over the collections against one
reference law, which does not depend on the trial ratio. The inverse states which carry weight
stay in a compact part of the chart (for the tests: in the input support, where the test is
smooth), uniformly in the ratio. So the jets of the integrals are continuous in the ratio.
Finiteness of the reference law, measurability and `1 ≤ Z` are `HistoryNormalisation`.
-/

public section

open MeasureTheory Set Filter SigmaModel.Compact SigmaModel.Hist
open scoped Topology

namespace SigmaModel.HistoryTrial

variable {X Y J : Type} {R n : ℕ} [NeZero R] [Fintype X] [Fintype Y] [DecidableEq X]
  [DecidableEq Y] [Fintype J] [LinearOrder J]
  {d : StepData X Y (Site R R) J n} {f : TrialFactors d} {θ C c₀ cPath : ℝ} {Q : ℕ}

/-- The facts of normalisation at every trial ratio, on the common reference law. -/
structure Normal (d : StepData X Y (Site R R) J n) (f : TrialFactors d) (E : Set d.Word) :
    Prop where
  finite : IsFiniteMeasure (collectionReference d.cap : Measure d.Collection)
  weight : ∀ θ ∈ trialRange, ∀ r ∈ d.chart,
    Measurable fun γ : d.Collection => (d.trial f θ).weight E r γ
  undo : ∀ r : State X Y n, Measurable fun γ : d.Collection => (back (trail γ) r).1
  nonneg : ∀ θ ∈ trialRange, ∀ r ∈ d.chart, ∀ γ : d.Collection,
    0 ≤ (d.trial f θ).weight E r γ
  one_le : ∀ θ ∈ trialRange, ∀ r ∈ d.chart, 1 ≤ (d.trial f θ).Z E r

theorem normal (hn : 3 ≤ n) (hC : 1 ≤ C) (hc₀ : 0 < c₀) (hcP : 0 < cPath) (hR : 3 ≤ R)
    (h : TrialHyp d f C Q c₀ cPath) (E : Set d.Word) (hE : MeasurableSet E) : Normal d f E := by
  have N := fun θ (hθ : θ ∈ trialRange) =>
    HistoryNormalisation.proof n hn C Q c₀ cPath hC hc₀ hcP R hR X Y J (d.trial f θ)
      (h.1 θ hθ).1 (h.1 θ hθ).2 E hE
  have h1 := one_mem h
  refine ⟨?_, fun θ hθ r _ => ?_, fun r => ?_, fun θ hθ r hr γ => ?_, fun θ hθ r hr => ?_⟩
  · have := (N 1 h1).1
    rwa [reference_trial] at this
  · exact (N θ hθ).2.2.1.comp (measurable_const.prodMk measurable_id :
      Measurable fun γ : d.Collection => (r, γ))
  · have hm : Measurable fun γ : d.Collection => ((d.trial f 1).weights E).undo r γ :=
      (N 1 h1).2.2.2.1.comp (measurable_const.prodMk measurable_id :
        Measurable fun γ : d.Collection => (r, γ))
    have he : (fun γ : d.Collection => ((d.trial f 1).weights E).undo r γ) =
        fun γ => (back (trail γ) r).1 :=
      funext fun γ => congrArg Prod.fst (undo_trial γ r)
    exact he ▸ hm
  · exact (N θ hθ).2.2.2.2.1 r hr γ
  · exact ((N θ hθ).2.2.2.2.2 r hr).2.1

/-- The partition integral as an integral of `term` against the common reference law. -/
theorem Z_eq_term (h : TrialHyp d f C Q c₀ cPath) (hθ : θ ∈ trialRange) (E : Set d.Word)
    {r : State X Y n} (hr : r ∈ d.chart) :
    (d.trial f θ).Z E r = ∫ γ, term f E (fun _ => 1) θ γ r
      ∂(collectionReference d.cap : Measure d.Collection) := by
  have h1 : (d.trial f θ).Z E r =
      ∫ γ, (d.trial f θ).weight E r γ ∂((d.trial f θ).weights E).reference := rfl
  rw [h1, reference_trial]
  refine integral_congr_ae (Eventually.of_forall fun γ => ?_)
  exact (mul_one _).symm.trans (weight_trial h hθ E (fun _ => 1) hr γ)

omit [NeZero R] [Fintype J] [LinearOrder J] in
/-- Jets at a state of two functions which agree on the chart. -/
theorem jointJet_eq_of_eqOn {D : Set (State X Y n)} (hD : IsOpen D) {g g' : State X Y n → ℝ}
    (he : EqOn g g' D) {r : State X Y n} (hr : r ∈ D) {m : ℕ} (I : Fin m → X ⊕ Y)
    (v : Fin m → Amb n) :
    jointJet g r I v =
      iteratedFDeriv ℝ m (lift g') (coords r) (fun j => Pi.single (I j) (v j)) := by
  have hl : lift g =ᶠ[𝓝 (coords r)] lift g' := by
    filter_upwards [(isOpen_amb hD).mem_nhds (coords_mem_amb hr)] with u hu
    obtain ⟨hn, hp⟩ := mem_amb.mp hu
    rw [lift_apply _ hn, lift_apply _ hn]
    exact he hp
  change iteratedFDeriv ℝ m (lift g) (coords r) (fun j => Pi.single (I j) (v j)) = _
  rw [(hl.iteratedFDeriv ℝ m).eq_of_nhds]

theorem partition_jets (h : TrialHyp d f C Q c₀ cPath) {E : Set d.Word} (N : Normal d f E)
    {r : State X Y n} (hr : r ∈ d.chart) {m : ℕ} (I : Fin m → X ⊕ Y) (v : Fin m → Amb n) :
    ContinuousOn (fun θ => jointJet ((d.trial f θ).Z E) r I v) trialRange := by
  have hchart : IsOpen d.chart := (base_props h).domains.1
  obtain ⟨K, hK, hrK, hKc⟩ := exists_compact_subset hchart hr
  obtain ⟨S, hS, hSc, -, hback⟩ := compact_back h (Fintype.card J * d.budget) K hK hKc
  have := N.finite
  have hg0 : ContDiffOn ℝ (⊤ : ℕ∞) (lift fun _ : State X Y n => (1 : ℝ)) (amb d.chart) :=
    contDiffOn_const.congr fun u hu => lift_apply _ (amb_sub_nonzero _ hu)
  obtain ⟨U, _, _, _, hjet⟩ := jets_integral h E (fun _ => 1) d.chart hchart subset_rfl hg0
    S hS hSc K hK hKc (interior K) isOpen_interior interior_subset r hrK
    (fun θ hθ γ hγ r' hr' hpos => hback θ hθ r' (interior_subset hr') (trail γ)
      (length_trail γ) (positive_trail h hθ hγ hpos))
    (collectionReference d.cap)
    (fun θ hθ r' hr' => by
      have hc := hKc (interior_subset hr')
      refine (N.weight θ hθ r' hc).aestronglyMeasurable.congr (Eventually.of_forall fun γ => ?_)
      exact (mul_one _).symm.trans (weight_trial h hθ E (fun _ => 1) hc γ))
  have hc := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => X ⊕ Y → Amb n) ℝ
    (fun j => Pi.single (I j) (v j))).continuous.comp_continuousOn (hjet m)
  refine hc.congr fun θ hθ => ?_
  exact jointJet_eq_of_eqOn hchart (fun r' hr' => Z_eq_term h hθ E hr') hr I v

/-- The integral against a normalised density. -/
theorem integral_normalised {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {w : Ω → ℝ}
    (g : Ω → ℝ) {Z : ℝ} (hw : Measurable w) (h0 : ∀ γ, 0 ≤ w γ / Z) :
    ∫ γ, g γ ∂μ.withDensity (fun γ => ENNReal.ofReal (w γ / Z)) = Z⁻¹ * ∫ γ, w γ * g γ ∂μ := by
  rw [integral_withDensity_eq_integral_toReal_smul₀
    (hw.div_const _).ennreal_ofReal.aemeasurable
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun γ => ?_)
  simp only [ENNReal.toReal_ofReal (h0 γ), smul_eq_mul]
  ring

/-- The conditional test as a quotient of two integrals against the reference law. -/
theorem test_eq_quotient (h : TrialHyp d f C Q c₀ cPath) (N : Normal d f ∅)
    (hθ : θ ∈ trialRange) {F : Config X n → ℝ} {r : State X Y n} (hr : r ∈ d.chart) :
    ∫ γ, F (((d.trial f θ).weights ∅).undo r γ) ∂(d.trial f θ).π ∅ r =
      (∫ γ, term f ∅ (fun _ => 1) θ γ r ∂(collectionReference d.cap : Measure d.Collection))⁻¹ *
        ∫ γ, term f ∅ (fun r' => F r'.1) θ γ r
          ∂(collectionReference d.cap : Measure d.Collection) := by
  have hZ := N.one_le θ hθ r hr
  have hw := N.weight θ hθ r hr
  have hlaw : (d.trial f θ).π ∅ r =
      (collectionReference d.cap : Measure d.Collection).withDensity fun γ =>
        ENNReal.ofReal ((d.trial f θ).weight ∅ r γ / (d.trial f θ).Z ∅ r) := by
    have h1 : (d.trial f θ).π ∅ r = ((d.trial f θ).weights ∅).reference.withDensity fun γ =>
        ENNReal.ofReal ((d.trial f θ).weight ∅ r γ / (d.trial f θ).Z ∅ r) := rfl
    exact h1.trans (congrArg (fun μ : Measure d.Collection => μ.withDensity fun γ =>
      ENNReal.ofReal ((d.trial f θ).weight ∅ r γ / (d.trial f θ).Z ∅ r))
      (reference_trial d f θ ∅))
  have hu : (fun γ : d.Collection => F (((d.trial f θ).weights ∅).undo r γ)) =
      fun γ => F (back (trail γ) r).1 :=
    funext fun γ => congrArg (fun z : State X Y n => F z.1) (undo_trial γ r)
  have key := integral_normalised (collectionReference d.cap : Measure d.Collection)
    (w := fun γ => (d.trial f θ).weight ∅ r γ) (fun γ => F (back (trail γ) r).1)
    (Z := (d.trial f θ).Z ∅ r) hw
    (fun γ => div_nonneg (N.nonneg θ hθ r hr γ) (zero_le_one.trans hZ))
  refine (congr (congrArg (fun (φ : d.Collection → ℝ) (μ : Measure d.Collection) =>
    ∫ γ, φ γ ∂μ) hu) hlaw).trans (key.trans ?_)
  exact congr (congrArg (fun a b : ℝ => a⁻¹ * b) (Z_eq_term h hθ ∅ hr))
    (integral_congr_ae (Eventually.of_forall fun γ =>
      weight_trial h hθ ∅ (fun r' => F r'.1) hr γ))

omit [NeZero R] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J] in
/-- A test of the first block is smooth over the states whose first block is in its domain. -/
theorem contDiffOn_lift_fst {F : Config X n → ℝ} {U : Set (Config X n)}
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension F) (ambientChart U))
    (D : Set (State X Y n)) (hD : ∀ r ∈ D, r.1 ∈ U) :
    ContDiffOn ℝ (⊤ : ℕ∞) (lift fun r : State X Y n => F r.1) (amb D) := by
  let P : (X ⊕ Y → Amb n) →L[ℝ] (X → Amb n) :=
    ContinuousLinearMap.pi fun x => ContinuousLinearMap.proj (Sum.inl x)
  have hmap : MapsTo P (amb D) (ambientChart U) := fun u hu => by
    obtain ⟨hn, hp⟩ := mem_amb.mp hu
    exact ⟨fun x => mem_nonzero.mp hn (Sum.inl x), hD _ hp⟩
  refine (hF.comp P.contDiff.contDiffOn hmap).congr fun u hu => ?_
  have hn := amb_sub_nonzero D hu
  have hx : ∀ x, P u x ≠ 0 := fun x => mem_nonzero.mp hn (Sum.inl x)
  rw [lift_apply _ hn]
  simp only [Function.comp_apply, normalizedExtension]
  rw [dite_eq_left hx]
  rfl

theorem tests_jets (h : TrialHyp d f C Q c₀ cPath) (N : Normal d f ∅) {F : Config X n → ℝ}
    {U : Set (Config X n)} (hF : Measurable F) (hU : IsOpen U)
    (hsupp : Prod.fst '' d.inputSupport ⊆ U)
    (hFs : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension F) (ambientChart U))
    {r : State X Y n} (hr : r ∈ d.output) {m : ℕ} (I : Fin m → X ⊕ Y) (v : Fin m → Amb n) :
    ContinuousOn (fun θ => jointJet (fun r' =>
      ∫ γ, F (((d.trial f θ).weights ∅).undo r' γ) ∂(d.trial f θ).π ∅ r') r I v)
      trialRange := by
  have hchart : IsOpen d.chart := (base_props h).domains.1
  have hrc : r ∈ d.chart := (base_props h).domains.2.2.2.2.2 hr
  have hcc : ∀ w, Continuous (d.cutoff w) := fun w => by
    have hs : ContDiffOn ℝ (⊤ : ℕ∞) (lift (d.cutoff w)) (amb univ) :=
      ((base_props h).cutoff w).2.1
    exact (hs.continuousOn.comp_continuous continuous_coords
      fun r' => coords_mem_amb (mem_univ r')).congr fun r' => lift_coords _ _
  obtain ⟨K, hK, hrK, hKc⟩ := exists_compact_subset hchart hrc
  set O : Set (State X Y n) := interior K ∩ ⋂ w, {r' | 0 < d.cutoff w r'} with hOdef
  have hO : IsOpen O := isOpen_interior.inter
    (isOpen_iInter_of_finite fun w => isOpen_lt continuous_const (hcc w))
  have hOK : O ⊆ K := inter_subset_left.trans interior_subset
  have hrO : r ∈ O := ⟨hrK, mem_iInter.mpr fun w => by
    have h1 : d.cutoff w r = 1 := (base_props h).outputCutoffs r hr w
    change 0 < d.cutoff w r
    rw [h1]
    exact one_pos⟩
  obtain ⟨S, hS, hSc, -, hback⟩ := compact_back h (Fintype.card J * d.budget) K hK hKc
  have := N.finite
  have hmem : ∀ θ ∈ trialRange, ∀ γ : d.Collection, Collection.Valid d.cap γ → ∀ r' ∈ O,
      (∀ g ∈ memberList γ, lw f θ g r' ≠ 0) → back (trail γ) r' ∈ S :=
    fun θ hθ γ hγ r' hr' hpos => hback θ hθ r' (hOK hr') (trail γ) (length_trail γ)
      (positive_trail h hθ hγ hpos)
  -- the denominator
  have hg1 : ContDiffOn ℝ (⊤ : ℕ∞) (lift fun _ : State X Y n => (1 : ℝ)) (amb d.chart) :=
    contDiffOn_const.congr fun u hu => lift_apply _ (amb_sub_nonzero _ hu)
  obtain ⟨U1, hU1, hr1, hs1, hj1⟩ := jets_integral h ∅ (fun _ => 1) d.chart hchart subset_rfl
    hg1 S hS hSc K hK hKc O hO hOK r hrO hmem (collectionReference d.cap)
    (fun θ hθ r' hr' => by
      have hc := hKc (hOK hr')
      refine (N.weight θ hθ r' hc).aestronglyMeasurable.congr (Eventually.of_forall fun γ => ?_)
      exact (mul_one _).symm.trans (weight_trial h hθ ∅ (fun _ => 1) hc γ))
  -- the numerator
  have hD : IsOpen (d.chart ∩ Prod.fst ⁻¹' U) := hchart.inter (hU.preimage continuous_fst)
  have hin : d.inputSupport ⊆ d.chart ∩ Prod.fst ⁻¹' U := fun z hz =>
    ⟨(base_props h).domains.2.2.2.2.1 ((base_props h).domains.2.2.2.1 hz),
      hsupp ⟨z, hz, rfl⟩⟩
  have hin' : IsCompact d.inputSupport := isClosed_closure.isCompact
  obtain ⟨U2, hU2, hr2, hs2, hj2⟩ := jets_integral h ∅ (fun r' => F r'.1) _ hD
    inter_subset_left (contDiffOn_lift_fst hFs _ fun _ hz => hz.2)
    d.inputSupport hin' hin K hK hKc O hO hOK r hrO
    (fun θ hθ γ hγ r' hr' hpos => by
      have hc : back (trail γ) r' ∈ d.chart := hSc (hmem θ hθ γ hγ r' hr' hpos)
      have hcut : ∀ w, 0 < d.cutoff w (back (trail γ) r') := fun w => by
        rw [← undo_eq_back]
        exact cutoff_undo_pos h hγ hpos (fun w => mem_iInter.mp hr'.2 w) w
      refine subset_closure (show 0 < d.inWeight (back (trail γ) r') from ?_)
      unfold StepData.inWeight
      rw [ite_eq_left hc]
      exact mul_pos (Real.exp_pos _) (Finset.prod_pos fun w _ => hcut w))
    (collectionReference d.cap)
    (fun θ hθ r' hr' => by
      have hc := hKc (hOK hr')
      refine ((N.weight θ hθ r' hc).mul (hF.comp (N.undo r'))).aestronglyMeasurable.congr
        (Eventually.of_forall fun γ => ?_)
      exact weight_trial h hθ ∅ (fun r' => F r'.1) hc γ)
  -- the quotient
  set Dn : ℝ → (X ⊕ Y → Amb n) → ℝ := fun θ => lift fun r' =>
    ∫ γ, term f ∅ (fun _ => 1) θ γ r' ∂(collectionReference d.cap : Measure d.Collection)
    with hDn
  set Nm : ℝ → (X ⊕ Y → Amb n) → ℝ := fun θ => lift fun r' =>
    ∫ γ, term f ∅ (fun r'' => F r''.1) θ γ r'
      ∂(collectionReference d.cap : Measure d.Collection) with hNm
  set V : Set (X ⊕ Y → Amb n) := U1 ∩ U2 ∩ amb d.chart with hVdef
  have hV : IsOpen V := (hU1.inter hU2).inter (isOpen_amb hchart)
  have hrV : coords r ∈ V := ⟨⟨hr1, hr2⟩, coords_mem_amb hrc⟩
  have hs1' : ∀ θ ∈ trialRange, ContDiffOn ℝ (⊤ : ℕ∞) (Dn θ) V := fun θ hθ =>
    (hs1 θ hθ).mono (inter_subset_left.trans inter_subset_left)
  have hs2' : ∀ θ ∈ trialRange, ContDiffOn ℝ (⊤ : ℕ∞) (Nm θ) V := fun θ hθ =>
    (hs2 θ hθ).mono (inter_subset_left.trans inter_subset_right)
  set W : Set (ℝ × ℝ) := {p | p.1 ≠ 0} with hWdef
  have hW : IsOpen W := isOpen_ne.preimage continuous_fst
  set q : ℝ × ℝ → ℝ := fun p => p.1⁻¹ * p.2 with hq
  have hqs : ContDiffOn ℝ (⊤ : ℕ∞) q W :=
    (contDiffOn_fst.inv fun _ hp => hp).mul contDiffOn_snd
  have hmap : ∀ θ ∈ trialRange, MapsTo (fun u => (Dn θ u, Nm θ u)) V W := by
    intro θ hθ u hu
    obtain ⟨hn, hp⟩ := mem_amb.mp hu.2
    change Dn θ u ≠ 0
    simp only [hDn, lift_apply _ hn, ← Z_eq_term h hθ ∅ hp]
    exact (zero_lt_one.trans_le (N.one_le θ hθ _ hp)).ne'
  have hpair : JetCont (fun θ u => (Dn θ u, Nm θ u)) trialRange (coords r) :=
    JetCont.prodMk hV hrV hs1' hs2' hj1 hj2
  have hquot : JetCont (fun θ => q ∘ fun u => (Dn θ u, Nm θ u)) trialRange (coords r) := by
    refine JetCont.comp (h := fun _ => q) hV hW hrV
      (fun θ hθ => (hs1' θ hθ).prodMk (hs2' θ hθ)) (fun _ _ => hqs) hmap hpair fun k => ?_
    have hcont : ContinuousOn (iteratedFDeriv ℝ k q) W :=
      (hqs.continuousOn_iteratedFDerivWithin (m := k)
        (WithTop.coe_le_coe.mpr le_top) hW.uniqueDiffOn).congr
        fun p hp => (iteratedFDerivWithin_of_isOpen k hW hp).symm
    exact hcont.comp hpair.value fun θ hθ => hmap θ hθ hrV
  have hc := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => X ⊕ Y → Amb n) ℝ
    (fun j => Pi.single (I j) (v j))).continuous.comp_continuousOn (hquot m)
  refine hc.congr fun θ hθ => ?_
  have hl : EqOn (fun r' => ∫ γ, F (((d.trial f θ).weights ∅).undo r' γ) ∂(d.trial f θ).π ∅ r')
      (fun r' => (∫ γ, term f ∅ (fun _ => 1) θ γ r'
          ∂(collectionReference d.cap : Measure d.Collection))⁻¹ *
        ∫ γ, term f ∅ (fun r'' => F r''.1) θ γ r'
          ∂(collectionReference d.cap : Measure d.Collection)) d.chart :=
    fun r' hr' => test_eq_quotient h N hθ hr'
  refine (jointJet_eq_of_eqOn hchart hl hrc I v).trans ?_
  have he : lift (fun r' => (∫ γ, term f ∅ (fun _ => 1) θ γ r'
          ∂(collectionReference d.cap : Measure d.Collection))⁻¹ *
        ∫ γ, term f ∅ (fun r'' => F r''.1) θ γ r'
          ∂(collectionReference d.cap : Measure d.Collection)) =ᶠ[𝓝 (coords r)]
      q ∘ fun u => (Dn θ u, Nm θ u) := by
    filter_upwards [hV.mem_nhds hrV] with u hu
    have hn := amb_sub_nonzero _ hu.2
    simp only [hq, hDn, hNm, Function.comp_apply, lift_apply _ hn]
  rw [(he.iteratedFDeriv ℝ m).eq_of_nhds]
  rfl

end SigmaModel.HistoryTrial

namespace SigmaModel

open SigmaModel.HistoryTrial

theorem HistoryTrialPartition.proof : HistoryTrialPartition.Stmt := by
  intro n hn C Q c₀ cPath hC hc₀ hcP R hR _ X Y J _ _ _ _ _ _ d f hrules hcont E hE r hr m I v
  have h : TrialHyp d f C Q c₀ cPath := ⟨hrules, hcont⟩
  exact partition_jets h (normal hn hC hc₀ hcP hR h E hE) hr I v

theorem HistoryTrialTests.proof : HistoryTrialTests.Stmt := by
  intro n hn C Q c₀ cPath hC hc₀ hcP R hR _ X Y J _ _ _ _ _ _ d f hrules hcont F U hF hU
    hsupp hFs r hr m I v
  have h : TrialHyp d f C Q c₀ cPath := ⟨hrules, hcont⟩
  exact tests_jets h (normal hn hC hc₀ hcP hR h ∅ MeasurableSet.empty) hF hU hsupp hFs hr I v

end SigmaModel
