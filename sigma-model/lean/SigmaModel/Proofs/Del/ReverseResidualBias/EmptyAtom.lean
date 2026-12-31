module

public import SigmaModel.Proofs.Del.ReverseResidualBias.SourceDensity
public import SigmaModel.Proofs.Del.ReverseResidualBias.TransportMarginal
public import SigmaModel.Proofs.Grad.ProjectionVariance.History

/-!
# The empty history in the restricted reverse draw

P2:L3800–3805 and P2:L3825–3835. The empty history atom has conditional
mass (1/Z). Its transport determines the target residual marginal
after multiplication by the source partition function for avoiding histories.
The empty collection calculation follows Hist/Normalisation/Proof.lean in this repository.
-/

public section

open MeasureTheory ProbabilityTheory
open SigmaModel.Compact SigmaModel.Hist SigmaModel.Stiff SigmaModel.Grad
open scoped ENNReal

namespace SigmaModel.DelReverseResidualBias

variable {g : Grid} [LinearOrder g.TestLabel]

private theorem empty_members (p : StepData g.X g.Y g.Y g.TestLabel 3) :
    memberList (Hist.empty : p.Collection) = [] := by
  have hm : members (Hist.empty : p.Collection) = ∅ :=
    Finset.filter_eq_empty_iff.2 fun j _ => by simp [Hist.empty]
  rw [memberList, hm]
  simp

theorem empty_undo (p : StepData g.X g.Y g.Y g.TestLabel 3)
    (r : State g.X g.Y 3) : Collection.undo (Hist.empty : p.Collection) r = r := by
  rw [Collection.undo, empty_members p]
  rfl

omit [LinearOrder g.TestLabel] in
private theorem empty_measurable (p : StepData g.X g.Y g.Y g.TestLabel 3) :
    MeasurableSet ({Hist.empty} : Set p.Collection) := by
  have e : ({Hist.empty} : Set p.Collection) =
      Set.univ.pi fun _ => Set.range (Sum.inl : Unit → Unit ⊕ p.Word) := by
    ext γ
    simp only [Set.mem_singleton_iff, Set.mem_univ_pi, Set.mem_range, funext_iff, Hist.empty]
    exact forall_congr' fun j => ⟨fun h => ⟨(), h.symm⟩, fun ⟨_, h⟩ => h.symm⟩
  rw [e]
  exact MeasurableSet.univ_pi fun _ => measurableSet_range_inl

/-- The empty collection is active at every point of the chart. -/
theorem empty_history_active (p : StepData g.X g.Y g.Y g.TestLabel 3)
    {r : State g.X g.Y 3} (hr : r ∈ p.chart) (E : Set p.Word) :
    p.active E r Hist.empty := by
  refine ⟨hr, ⟨fun j w hw => ?_, fun j k w w' _ hw => ?_⟩, fun w hw => ?_⟩
  · exact (Sum.inl_ne_inr hw).elim
  · exact (Sum.inl_ne_inr hw).elim
  · rw [empty_members p] at hw
    exact absurd hw List.not_mem_nil

/-- The reverse history law gives its empty collection mass equal to the inverse
partition function. -/
theorem empty_history_mass (p : StepData g.X g.Y g.Y g.TestLabel 3)
    {r : State g.X g.Y 3} (hr : r ∈ p.chart) (E : Set p.Word)
    (hRef : (p.weights E).reference {Hist.empty} = 1) :
    p.π E r {Hist.empty} = ENNReal.ofReal (1 / p.Z E r) := by
  have hactive := empty_history_active p hr E
  have hw : p.weight E r Hist.empty = 1 := by
    classical
    rw [StepData.weight, ite_eq_left hactive, StepData.exponent, empty_undo p, empty_members p]
    simp
  change ((p.weights E).reference.withDensity
    (fun γ => ENNReal.ofReal (p.weight E r γ / p.Z E r))) {Hist.empty} = _
  rw [withDensity_apply _ (empty_measurable p),
    setLIntegral_congr_fun (empty_measurable p)
      (g := fun _ => ENNReal.ofReal (1 / p.Z E r)) (fun γ hγ => by
        rw [Set.mem_singleton_iff.mp hγ, hw]), lintegral_const,
    Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, hRef, mul_one]

omit [LinearOrder g.TestLabel] in
private theorem lintegral_empty (p : StepData g.X g.Y g.Y g.TestLabel 3)
    (μ : Measure p.Collection) (f : p.Collection → ℝ≥0∞) :
    (∫⁻ γ in {Hist.empty}, f γ ∂μ) = f Hist.empty * μ {Hist.empty} := by
  rw [setLIntegral_congr_fun (empty_measurable p) (g := fun _ => f Hist.empty)
    (fun γ hγ => by rw [Set.mem_singleton_iff.mp hγ]), lintegral_const,
    Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]

private theorem source_cut_fibres (p : StepData g.X g.Y g.Y g.TestLabel 3)
    (V : Config g.Y 3) (q : Config g.X 3)
    (F : Finset g.Y) (S : Config g.X 3) (χ : PassProfile (1/2) 1) (v : ℝ)
    (hm : Measurable (DelJointCut p F S χ v)) (hr : (q,V) ∈ p.chart)
    [IsProbabilityMeasure (p.π ∅ (q,V))]
    (hw : Measurable (p.weight ∅ (q,V))) (hw₀ : ∀ γ, 0 ≤ p.weight ∅ (q,V) γ)
    (hZ : 0 ≤ p.Z ∅ (q,V)) (hRef : (p.weights ∅).reference {Hist.empty} = 1) :
    (∫⁻ γ, ENNReal.ofReal (DelJointCut p F S χ v (q,γ)) ∂p.π ∅ (q,V)) =
      (∫⁻ γ in {Hist.empty}, ENNReal.ofReal (DelJointCut p F S χ v (q,γ)) ∂p.π ∅ (q,V)) *
        ENNReal.ofReal (p.Z {w | ¬ Disjoint w.sites F} (q,V)) := by
  classical
  let A := DelJointCut p F S χ v (q,Hist.empty)
  have hA : 0 ≤ A := by
    unfold A DelJointCut
    rw [ite_eq_left (by simp [empty_members p])]
    exact Finset.prod_nonneg fun x _ => (χ.bounds _).1
  have hcut (γ : p.Collection) :
      DelJointCut p F S χ v (q,γ) = if ∀ w ∈ memberList γ, w ∉ {w | ¬ Disjoint w.sites F}
        then A else 0 := by
    unfold A DelJointCut
    have he : ∀ w ∈ memberList (Hist.empty : p.Collection), Disjoint w.sites F := by
      simp [empty_members p]
    rw [ite_eq_left he]
    by_cases ha : ∀ w ∈ memberList γ, Disjoint w.sites F
    · rw [ite_eq_left ha, ite_eq_left (by simpa using ha)]
    · rw [ite_eq_right ha, ite_eq_right (by simpa using ha)]
  have hbounds (γ : p.Collection) : 0 ≤ DelJointCut p F S χ v (q,γ) ∧
      DelJointCut p F S χ v (q,γ) ≤ 1 := by
    unfold DelJointCut
    split
    · exact ⟨Finset.prod_nonneg fun _ _ => (χ.bounds _).1,
        Finset.prod_le_one₀ (fun _ _ => (χ.bounds _).1) fun _ _ => (χ.bounds _).2⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have hint : Integrable (fun γ => DelJointCut p F S χ v (q,γ)) (p.π ∅ (q,V)) :=
    Integrable.of_bound (hm.comp measurable_prodMk_left).aestronglyMeasurable 1
      (.of_forall fun γ => by rw [Real.norm_of_nonneg (hbounds γ).1]; exact (hbounds γ).2)
  rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun γ => (hbounds γ).1)]
  let E : Set p.Word := {w | ¬ Disjoint w.sites F}
  have hmean := average_avoiding p E (q,V) hw hw₀ hZ A
  have heq : (∫ γ, DelJointCut p F S χ v (q,γ) ∂p.π ∅ (q,V)) = A * (p.Z E (q,V) / p.Z ∅ (q,V)) := by
    rw [← hmean]
    refine integral_congr_ae (.of_forall fun γ => (hcut γ).trans ?_)
    by_cases h : ∀ a ∈ memberList γ, a ∉ E
    · exact (ite_eq_left h).trans (ite_eq_left h).symm
    · exact (ite_eq_right h).trans (ite_eq_right h).symm
  rw [heq, lintegral_empty, empty_history_mass p hr _ hRef,
    mul_assoc, ← ENNReal.ofReal_mul (div_nonneg zero_le_one hZ), ← ENNReal.ofReal_mul hA]
  congr 1
  unfold E
  ring

/-- The joint draw is the composition-product of the residual law and the history kernel. -/
theorem joint_draw_eq (D : ConditionalData g 2)
    (p : StepData g.X g.Y g.Y g.TestLabel 3) (V : Config g.Y 3) (K : Kernel (Config g.X 3)
      p.Collection) [IsSFiniteKernel K] [SFinite (compactResidual D V)]
    (hK : ∀ q, K q = p.π ∅ (q,V)) :
    DelJointDraw D p V = compactResidual D V ⊗ₘ K := by
  unfold DelJointDraw
  rw [Measure.compProd_eq_comp_prod]
  congr 1
  funext q
  rw [Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod, hK]

omit [LinearOrder g.TestLabel] in
private theorem residual_ae_chart (D : ConditionalData g 2) (V : Config g.Y 3) :
    ∀ᵐ q ∂compactResidual D V, q ∈ chart D.tests.τ := by
  unfold compactResidual Grid.conditionalFine
  exact (withDensity_absolutelyContinuous _ _).ae_le
    (ae_restrict_mem (CompactLocalCentres.isOpen_chart _).measurableSet)

/-- The target fibre integral of the unnormalized transported density is determined
by the transported empty atom and the source partition function of avoiding histories. -/
theorem transported_cut_fibres (D : ConditionalData g 2)
    (p : StepData g.X g.Y g.Y g.TestLabel 3) (V V' : Config g.Y 3)
    (F P₀ : Finset g.Y) (Sstar : Config g.Y 3 → Config g.X 3)
    (χ : PassProfile (1/2) 1) (v eps a₀ : ℝ) (T : Config g.X 3 ≃ Config g.X 3)
    (htr : DelRestrictedTransport D p Sstar V V' P₀ F eps v χ T a₀)
    [IsProbabilityMeasure (compactResidual D V)] [IsProbabilityMeasure (compactResidual D V')]
    {C c₀ cPath : ℝ} {P : ℕ} (hp : RuleProperties p C P c₀ cPath) (hs : RuleSmooth p C P)
    (hR : 3 ≤ g.coarse) (hchart : p.chart = {r | r.1 ∈ chart D.tests.τ}) :
    let E : Set p.Word := {w | ¬ Disjoint w.sites F}
    let ψ := DelJointCut p F (Sstar V) χ v
    let ι (z : Config g.X 3 × p.Collection) :=
      Real.exp (a₀ + D.b * DelTransportIncrement D p V V' T (T.symm z.1,z.2))
    ∀ᵐ q ∂compactResidual D V',
      (∫⁻ γ, ENNReal.ofReal (ψ (T.symm q, γ) * ι (q,γ)) ∂p.π ∅ (q,V')) =
        ENNReal.ofReal (p.Z E (T.symm q,V)) *
          (ENNReal.ofReal (ψ (T.symm q,Hist.empty) * ι (q,Hist.empty)) *
            ENNReal.ofReal (1 / p.Z ∅ (q,V'))) := by
  intro E ψ ι
  obtain ⟨hTm, hIm, hψ, hι, -, -, hmap, -⟩ := htr
  let G : Config g.X 3 ≃ᵐ Config g.X 3 := ⟨T, hTm, hIm⟩
  obtain ⟨hC, -, hc, hcp⟩ := hp.positive
  have hNorm := HistoryNormalisation.proof 3 le_rfl C P c₀ cPath hC hc hcp
    g.coarse hR g.X g.Y g.TestLabel p hp hs
  obtain ⟨hfin, hRef, hw, -, hweight, hprob⟩ := hNorm ∅ MeasurableSet.empty
  obtain ⟨κ, hκfin, hκ⟩ := GradProjectionVariance.exists_lawKernel p le_rfl hR hp hs
  let := hκfin
  let K (U : Config g.Y 3) := κ.comap (fun q : Config g.X 3 => (q,U)) measurable_prodMk_right
  have he (U : Config g.Y 3) (q : Config g.X 3) : K U q = p.π ∅ (q,U) := hκ (q,U)
  let ρ₀ := DelJointDraw D p V
  let ρ₁ := DelJointDraw D p V'
  have hJ₀ : ρ₀ = compactResidual D V ⊗ₘ K V := joint_draw_eq D p V _ (he V)
  have hJ₁ : ρ₁ = compactResidual D V' ⊗ₘ K V' := joint_draw_eq D p V' _ (he V')
  let w₀ (z : Config g.X 3 × p.Collection) := ENNReal.ofReal (ψ z)
  let w₁ (z : Config g.X 3 × p.Collection) := ENNReal.ofReal (ψ (T.symm z.1,z.2) * ι z)
  let β (q : Config g.X 3) := ENNReal.ofReal (p.Z E (q,V))
  let Λ := ρ₀.withDensity w₀
  have hE : MeasurableSet E := HistoryJetInsertion.measurableSet_word_shape (fun s =>
    ¬ Disjoint (s.1.biUnion fun j => (p.rules j).patch) F)
  have hβ : Measurable β := by
    obtain ⟨hν, -, hWE, -⟩ := hNorm E hE
    have := hν
    exact ((hWE.stronglyMeasurable.integral_prod_right').measurable.comp
      (measurable_id.prodMk measurable_const)).ennreal_ofReal
  have hA := empty_measurable p
  have hsrc : Λ.map Prod.fst =
      ((Λ.restrict (Prod.snd ⁻¹' {Hist.empty})).map Prod.fst).withDensity β := by
    unfold Λ
    rw [hJ₀, weighted_fibre_marginal _ _ _ hψ.ennreal_ofReal hA]
    nth_rw 1 [← Measure.restrict_univ (μ := (compactResidual D V ⊗ₘ K V).withDensity w₀)]
    rw [← Set.preimage_univ (f := Prod.snd), weighted_fibre_marginal _ _ _ hψ.ennreal_ofReal
      MeasurableSet.univ]
    simp only [Measure.restrict_univ]
    have hfib : Measurable (fun q => ∫⁻ γ in {Hist.empty}, w₀ (q,γ) ∂K V q) := by
      simp_rw [← lintegral_indicator hA]
      exact Measurable.lintegral_kernel_prod_right' (κ := K V)
        (hψ.ennreal_ofReal.indicator (measurable_snd hA))
    rw [← withDensity_mul _ hfib hβ]
    refine withDensity_congr_ae ((residual_ae_chart D V).mono fun q hq => ?_)
    have hr : (q,V) ∈ p.chart := by rw [hchart]; exact hq
    have := (hprob _ hr).2.2.1
    simpa only [he, Pi.mul_apply] using source_cut_fibres p V q F (Sstar V) χ v hψ hr
      (hw.comp (measurable_const.prodMk measurable_id)) (hweight _ hr)
      (zero_le_one.trans (hprob _ hr).2.1) hRef
  have hcomp : Measurable (fun z : Config g.X 3 × p.Collection => (T.symm z.1,z.2)) :=
    (hIm.comp measurable_fst).prodMk measurable_snd
  have hw₁ : Measurable w₁ :=
    ((hψ.comp hcomp).mul (((hι.comp hcomp).const_mul _).const_add _).exp).ennreal_ofReal
  have hm : Λ.map (fun z => (G z.1,z.2)) = (compactResidual D V' ⊗ₘ K V').withDensity w₁ :=
    hmap.trans (congrArg (fun ρ => ρ.withDensity w₁) hJ₁)
  have ha := transported_marginal_density Λ (compactResidual D V') (K V') G hA w₁ hw₁ hm β hβ hsrc
  filter_upwards [ha, residual_ae_chart D V'] with q hq hcq
  have hr : (q,V') ∈ p.chart := by rw [hchart]; exact hcq
  rw [he, lintegral_empty p, empty_history_mass p hr _ hRef] at hq
  exact hq

/-- The history mean of the normalized target density, expressed in terms of
the empty atom and partition functions. The derivative of this representative
uses only the endpoint spins. -/
theorem target_mean_eq_ae (D : ConditionalData g 2)
    (p : StepData g.X g.Y g.Y g.TestLabel 3) (V V' : Config g.Y 3)
    (F P₀ : Finset g.Y) (Sstar : Config g.Y 3 → Config g.X 3)
    (χ : PassProfile (1/2) 1) (v eps a₀ : ℝ) (T : Config g.X 3 ≃ Config g.X 3)
    (htr : DelRestrictedTransport D p Sstar V V' P₀ F eps v χ T a₀)
    [IsProbabilityMeasure (compactResidual D V)] [IsProbabilityMeasure (compactResidual D V')]
    {C c₀ cPath : ℝ} {P : ℕ} (hp : RuleProperties p C P c₀ cPath) (hs : RuleSmooth p C P)
    (hR : 3 ≤ g.coarse) (hchart : p.chart = {r | r.1 ∈ chart D.tests.τ}) :
    let E : Set p.Word := {w | ¬ Disjoint w.sites F}
    ∀ᵐ q ∂compactResidual D V',
      (∫ γ, DelTargetDensity D p V V' F (Sstar V) χ v T a₀ (q,γ) ∂p.π ∅ (q,V')) =
        DelTargetDensity D p V V' F (Sstar V) χ v T a₀ (q,Hist.empty) *
          (p.Z E (T.symm q,V) / p.Z ∅ (q,V')) := by
  intro E
  have hF := transported_cut_fibres D p V V' F P₀ Sstar χ v eps a₀ T htr hp hs hR hchart
  dsimp only at hF
  obtain ⟨-, -, hm, hi, -, -, -, -⟩ := htr
  obtain ⟨hC, -, hc, hcp⟩ := hp.positive
  have hNorm := HistoryNormalisation.proof 3 le_rfl C P c₀ cPath hC hc hcp g.coarse hR
    g.X g.Y g.TestLabel p hp hs ∅ MeasurableSet.empty
  filter_upwards [hF, residual_ae_chart D V'] with q hq hqc
  let ψ (γ : p.Collection) := DelJointCut p F (Sstar V) χ v (T.symm q,γ)
  let w (γ : p.Collection) :=
    ψ γ * Real.exp (a₀ + D.b * DelTransportIncrement D p V V' T (T.symm q,γ))
  have hw : Measurable w := (hm.comp measurable_prodMk_left).mul
    ((((hi.comp measurable_prodMk_left).const_mul _).const_add _).exp)
  have hψ (γ : p.Collection) : 0 ≤ ψ γ := by
    unfold ψ DelJointCut
    split
    · exact Finset.prod_nonneg fun _ _ => (χ.bounds _).1
    · exact le_rfl
  have hw₀ : ∀ γ, 0 ≤ w γ := fun γ => mul_nonneg (hψ γ) (Real.exp_nonneg _)
  have hr : (q,V') ∈ p.chart := by rw [hchart]; exact hqc
  have hZ : 0 ≤ p.Z ∅ (q,V') :=
    zero_le_one.trans (hNorm.2.2.2.2.2 _ hr).2.1
  have hZE : 0 ≤ p.Z E (T.symm q,V) :=
    integral_nonneg fun γ => HistoryNormalisation.weight_nonneg E (T.symm q,V) γ
  change (∫⁻ γ, ENNReal.ofReal (w γ) ∂p.π ∅ (q,V')) = _ at hq
  have htop : (∫⁻ γ, ENNReal.ofReal (w γ) ∂p.π ∅ (q,V')) ≠ ∞ := by
    rw [hq]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
  have hint := (lintegral_ofReal_ne_top_iff_integrable hw.aestronglyMeasurable
    (.of_forall hw₀)).1 htop
  have hmean := congrArg ENNReal.toReal hq
  rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall hw₀),
    ENNReal.toReal_ofReal (integral_nonneg hw₀), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hZE, ENNReal.toReal_ofReal (div_nonneg zero_le_one hZ)] at hmean
  have hwe : 0 ≤ DelJointCut p F (Sstar V) χ v (T.symm q,Hist.empty) *
      Real.exp (a₀ + D.b * DelTransportIncrement D p V V' T (T.symm q,Hist.empty)) :=
    hw₀ Hist.empty
  rw [ENNReal.toReal_ofReal hwe] at hmean
  unfold DelTargetDensity
  rw [integral_div, hmean]
  ring

private theorem ae_transferred_support {Q Γ : Type*} [MeasurableSpace Q] [MeasurableSpace Γ]
    (μ ν : Measure (Q × Γ)) (T : Q ≃ᵐ Q) {A : Set Q}
    (hA : ∀ᵐ z ∂μ, z.1 ∈ A) {w : Q × Γ → ℝ} (hw : Measurable w)
    (hm : μ.map (fun z => (T z.1,z.2)) = ν.withDensity (fun z => ENNReal.ofReal (w z))) :
    ∀ᵐ z ∂ν, 0 < w z → T.symm z.1 ∈ A := by
  let move (z : Q × Γ) := (T z.1,z.2)
  let back (z : Q × Γ) := (T.symm z.1,z.2)
  have hm₁ : Measurable move := (T.measurable.comp measurable_fst).prodMk measurable_snd
  have hb₁ : Measurable back := (T.symm.measurable.comp measurable_fst).prodMk measurable_snd
  have hback : (μ.map move).map back = μ := by
    rw [Measure.map_map hb₁ hm₁]
    have e : back ∘ move = id := by funext z; simp [back, move]
    rw [e, Measure.map_id]
  have hsrc : ∀ᵐ z ∂μ.map move, T.symm z.1 ∈ A := by
    change ∀ᵐ z ∂μ.map move, (back z).1 ∈ A
    refine ae_of_ae_map (p := fun z => z.1 ∈ A) hb₁.aemeasurable ?_
    rw [hback]
    exact hA
  change μ.map move = _ at hm
  rw [hm, ae_withDensity_iff hw.ennreal_ofReal] at hsrc
  exact hsrc.mono fun z hz h => hz (ENNReal.ofReal_pos.mpr h).ne'

private theorem property_at_empty (p : StepData g.X g.Y g.Y g.TestLabel 3)
    {r : State g.X g.Y 3} (hr : r ∈ p.chart) (hZ : 0 < p.Z ∅ r)
    (hRef : (p.weights ∅).reference {Hist.empty} = 1)
    {good : p.Collection → Prop} (hgood : ∀ᵐ γ ∂p.π ∅ r, good γ) :
    good Hist.empty := by
  have hsingle : p.π ∅ r {Hist.empty} ≠ 0 := by
    rw [empty_history_mass p hr _ hRef]
    exact (ENNReal.ofReal_pos.mpr (div_pos one_pos hZ)).ne'
  by_contra hbad
  have hnull : ∀ᵐ γ ∂p.π ∅ r, γ ∉ ({Hist.empty} : Set p.Collection) := by
    filter_upwards [hgood] with γ hγ hmem
    rw [Set.mem_singleton_iff.mp hmem] at hγ
    exact hbad hγ
  exact hsingle (by simpa only [not_not, Set.ofPred_mem_eq] using ae_iff.1 hnull)

/-- The pulled-back fine field belongs to any full-measure source set wherever
the transported cutoff at the empty history is positive. -/
theorem target_cut_support (D : ConditionalData g 2)
    (p : StepData g.X g.Y g.Y g.TestLabel 3) (V V' : Config g.Y 3)
    (F P₀ : Finset g.Y) (Sstar : Config g.Y 3 → Config g.X 3)
    (χ : PassProfile (1/2) 1) (v eps a₀ : ℝ) (T : Config g.X 3 ≃ Config g.X 3)
    (htr : DelRestrictedTransport D p Sstar V V' P₀ F eps v χ T a₀)
    [IsProbabilityMeasure (compactResidual D V)] [IsProbabilityMeasure (compactResidual D V')]
    {C c₀ cPath : ℝ} {P : ℕ} (hp : RuleProperties p C P c₀ cPath) (hs : RuleSmooth p C P)
    (hR : 3 ≤ g.coarse) (hchart : p.chart = {r | r.1 ∈ chart D.tests.τ})
    {S : Set (Config g.X 3)} (hSm : MeasurableSet S)
    (hS : ∀ᵐ q ∂compactResidual D V, q ∈ S) :
    ∀ᵐ q ∂compactResidual D V',
      0 < DelJointCut p F (Sstar V) χ v (T.symm q,Hist.empty) → T.symm q ∈ S := by
  obtain ⟨hTm, hIm, hψ, hi, -, -, hmap, -⟩ := htr
  let G : Config g.X 3 ≃ᵐ Config g.X 3 := ⟨T, hTm, hIm⟩
  obtain ⟨hC, -, hc, hcp⟩ := hp.positive
  have hNorm := HistoryNormalisation.proof 3 le_rfl C P c₀ cPath hC hc hcp
    g.coarse hR g.X g.Y g.TestLabel p hp hs ∅ MeasurableSet.empty
  obtain ⟨κ, hκfin, hκ⟩ := GradProjectionVariance.exists_lawKernel p le_rfl hR hp hs
  let := hκfin
  let K (U : Config g.Y 3) := κ.comap (fun q : Config g.X 3 => (q,U)) measurable_prodMk_right
  have he (U : Config g.Y 3) (q : Config g.X 3) : K U q = p.π ∅ (q,U) := hκ (q,U)
  let ψ := DelJointCut p F (Sstar V) χ v
  let unmove (z : Config g.X 3 × p.Collection) := (T.symm z.1,z.2)
  have hun : Measurable unmove := (hIm.comp measurable_fst).prodMk measurable_snd
  let w₁ (z : Config g.X 3 × p.Collection) :=
    ψ (unmove z) * Real.exp (a₀ + D.b * DelTransportIncrement D p V V' T (unmove z))
  have hw₁ : Measurable w₁ :=
    (hψ.comp hun).mul (((hi.comp hun).const_mul _).const_add _).exp
  let Λ := (DelJointDraw D p V).withDensity (fun z => ENNReal.ofReal (ψ z))
  have hJ₀ := joint_draw_eq D p V _ (he V)
  have hJ₁ := joint_draw_eq D p V' _ (he V')
  have hgood : ∀ᵐ z ∂Λ, z.1 ∈ S := by
    apply (withDensity_absolutelyContinuous _ _).ae_le
    rw [hJ₀]
    exact Measure.ae_compProd_of_ae_ae (measurable_fst hSm)
      (hS.mono fun q hq => .of_forall fun _ => hq)
  have hsupp := ae_transferred_support Λ (DelJointDraw D p V') G hgood hw₁ hmap
  have hpos : ∀ᵐ z ∂DelJointDraw D p V', 0 < ψ (unmove z) → T.symm z.1 ∈ S :=
    hsupp.mono fun _ hz h => hz (mul_pos h (Real.exp_pos _))
  rw [hJ₁] at hpos
  filter_upwards [Measure.ae_ae_of_ae_compProd hpos, residual_ae_chart D V'] with q hq hqc
  intro hcut
  have hr : (q,V') ∈ p.chart := by rw [hchart]; exact hqc
  rw [he] at hq
  exact property_at_empty p hr (zero_lt_one.trans_le (hNorm.2.2.2.2.2 _ hr).2.1)
    hNorm.2.1 hq hcut

end SigmaModel.DelReverseResidualBias
