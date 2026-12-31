module

public import KPZ.Proofs.Sec10.Localisation.Free
public import KPZ.Defs.StationaryLaw
import KPZ.Proofs.Sec08.StationaryRemoval.Restriction
import KPZ.Proofs.Sec08.StationaryRemoval.Laws
import KPZ.Proofs.Foundations.StartTransport
import KPZ.Proofs.Closed.FoundationsStationaryInvariance
import KPZ.Proofs.Closed.FoundationsFlowBasic
import KPZ.Proofs.Foundations.Flow.Stationary.Tools
import KPZ.Proofs.Foundations.Flow.Pullback.Blocks
import KPZ.Proofs.Foundations.Measurability.Mass
import KPZ.Proofs.Foundations.Measurability.Weight
import KPZ.Proofs.Foundations.Measurability.Sampled
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Foundations.Locality.Series

/-! Extending the sampled path to the left from an independent stationary
start, as in Step 2 of the proof of Proposition 10.5. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.LocalisationProof

open Foundations

/-- On the product space of a start and the white noise, the evolved height
is independent of the noise after its observation time. The regional version
of the flow agrees almost surely with the given flow. -/
public theorem product_flow_indep {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {l : ℝ≥0∞} {ξ : NoiseSpace l → Ω → ℝ} {μ : Measure Height}
    [IsProbabilityMeasure μ] {η : Mollifier} {d v s t : ℝ} (hst : s ≤ t)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) (hper : ∀ᵐ h : Height ∂μ, IsPeriodic l h) :
    let ζ : NoiseSpace l → Height × Ω → ℝ := fun f q => ξ f q.2
    let H : Height × Ω → Height := fun q => flow η d v ζ s t q.1 q
    Indep (MeasurableSpace.comap H inferInstance) (noiseSigma ζ (Ici t ×ˢ univ)) (μ.prod P) := by
  intro ζ H
  have hζ := Foundations.StationaryProof.product_noise hξ μ
  have hslab : Icc s t ⊆ Iic t := Icc_subset_Iic_self
  have hle := Regional.noiseSigma_mono (ξ := ζ)
    (prod_mono hslab (Subset.rfl : (univ : Set Plane) ⊆ univ))
  let ambient : MeasurableSpace (Height × Ω) := inferInstance
  let A := MeasurableSpace.comap (Prod.fst : Height × Ω → Height) inferInstance
  let B := noiseSigma ζ (Icc s t ×ˢ univ)
  let C := noiseSigma ζ (Ici t ×ˢ univ)
  let _ : MeasurableSpace (Height × Ω) := ambient
  have hBC : Indep B C (μ.prod P) :=
    indep_of_indep_of_le_left (Pullback.time_indep hζ.toIsWhiteNoise t) hle
  have hi : Indep (A ⊔ B) C (μ.prod P) := by
    apply StationaryRemovalProof.indep_join_left measurable_fst.comap_le
      (Regional.noiseSigma_le hζ.toIsWhiteNoise) (Regional.noiseSigma_le hζ.toIsWhiteNoise) hBC
    exact indep_of_indep_of_le_right (Foundations.StationaryProof.product_indep hξ μ univ)
      (sup_le (Regional.noiseSigma_mono (subset_univ _)) (Regional.noiseSigma_mono (subset_univ _)))
  obtain ⟨Ψ, hΨ, hΨeq⟩ :=
    (flowBasic η d v l hd hv hdl hlt _ (μ.prod P) ζ hζ s t hst).2.1
  let U (q : Height × Ω) := Ψ ((t, q.1), q)
  have hU : Measurable[A ⊔ B] U := by
    have hfst : Measurable[A ⊔ B] (Prod.fst : Height × Ω → Height) :=
      measurable_iff_comap_le.2 le_sup_left
    exact hΨ.comp ((measurable_const.prodMk hfst).prodMk (measurable_id'' le_sup_right))
  have hUeq : H =ᵐ[μ.prod P] U := by
    filter_upwards [hΨeq t ⟨hst, le_rfl⟩,
      (measurePreserving_fst (μ := μ) (ν := P)).quasiMeasurePreserving.ae hper] with q hq hp
    exact hq _ hp
  have hh : @IndepFun (Height × Ω) Height (Height × Ω) _ _ C U id (μ.prod P) := by
    rw [@IndepFun_iff_Indep (Height × Ω) Height (Height × Ω) ambient inferInstance C
      U id (μ.prod P), MeasurableSpace.comap_id]
    exact indep_of_indep_of_le_left hi hU.comap_le
  have hh' := hh.congr hUeq.symm (EventuallyEq.rfl : id =ᵐ[μ.prod P] id)
  change Indep (MeasurableSpace.comap H inferInstance) (C.comap id) (μ.prod P) at hh'
  simpa only [MeasurableSpace.comap_id] using hh'

private theorem sampled_event_eq {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {η : Mollifier} {l : ℝ≥0∞} {ξ : NoiseSpace l → Ω → ℝ}
    (hξ : IsRegularWhiteNoise l ξ P) {d v : ℝ} (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    {s u : ℝ} {J : Set ℝ} (hJ : MeasurableSet J)
    (ν : Kernel Ω (Plane × Plane)) [IsMarkovKernel ν]
    {E : Set Path} (hE : MeasurableSet E) :
    sampledLaw η d v P ξ J s u ν (Prod.snd ⁻¹' E) =
      ∫⁻ ω, (mass η d v ξ J s u ν ω)⁻¹ *
        pathMass η d v ξ J s u ν (E.indicator 1) ω ∂P := by
  let W (p : Ω × Path) := ENNReal.ofReal (weight η d v ξ (J ∩ Icc s u) p.2 p.1)
  let G := E.indicator (1 : Path → ℝ≥0∞)
  let m := mass η d v ξ J s u ν
  let S := (Prod.snd : Ω × Path → Path) ⁻¹' E
  let κ := bridgeKernel s u ∘ₖ ν
  have hG : Measurable G := measurable_one.indicator hE
  have hW : Measurable W :=
    ((Measurability.measurable_weight η hd hv hl hξ.measurable_uncurry (hJ.inter measurableSet_Icc)
      ((Metric.isBounded_Icc s u).subset inter_subset_right)).comp measurable_swap).ennreal_ofReal
  have hm : Measurable m := by
    unfold m
    rw [mass_eq_pathMass]
    exact Measurability.measurable_pathMass η hd hv hl hξ.measurable_uncurry hJ s u ν measurable_one
  have hρ : Measurable (fun p : Ω × Path => (m p.1)⁻¹ * W p) :=
    (hm.inv.comp measurable_fst).mul hW
  have hF (ω : Ω) : Measurable (fun X => G X * W (ω, X)) :=
    hG.mul (hW.comp measurable_prodMk_left)
  unfold sampledLaw
  change ((P ⊗ₘ κ).withDensity (fun p => (m p.1)⁻¹ * W p)) S = _
  have hS : MeasurableSet S := measurable_snd hE
  rw [withDensity_apply _ hS, ← lintegral_indicator hS]
  have he (z : Ω × Path) : S.indicator (fun p => (m p.1)⁻¹ * W p) z =
      (m z.1)⁻¹ * (G z.2 * W z) := by
    by_cases hz : z.2 ∈ E
    · have hSz : z ∈ S := hz
      simp only [indicator_of_mem hSz, G, indicator_of_mem hz, Pi.one_apply, one_mul]
    · have hSz : z ∉ S := hz
      simp only [indicator_of_notMem hSz, G, indicator_of_notMem hz, zero_mul, mul_zero]
  simp_rw [he]
  have htest : Measurable (fun p : Ω × Path => (m p.1)⁻¹ * (G p.2 * W p)) :=
    (hm.inv.comp measurable_fst).mul ((hG.comp measurable_snd).mul hW)
  rw [Measure.lintegral_compProd htest]
  refine lintegral_congr fun ω => ?_
  change (∫⁻ X, (m ω)⁻¹ * (G X * W (ω, X)) ∂κ ω) = _
  rw [lintegral_const_mul _ (hF ω)]
  exact congrArg (fun z : ℝ≥0∞ => (m ω)⁻¹ * z)
    (Measurability.pathMass_eq_lintegral_comp η ξ J s u ν hF ω).symm

/-- Restricting the longer sampled path at the stationary cut, with the
normalizing mass canceled before integrating over the noise. -/
public theorem sampled_stationary_cut {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {η : Mollifier} {l : ℝ≥0∞} {ξ : NoiseSpace l → Ω → ℝ}
    (hξ : IsRegularWhiteNoise l ξ P) {d v : ℝ} (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    {a u : ℝ} (ha : 0 < a) (hu : 0 < u) (y : Plane)
    {H : Ω → Height} (hH : Measurable H) (hper : ∀ᵐ ω ∂P, IsPeriodic l (H ω))
    (ν₀ ν : Kernel Ω (Plane × Plane)) [IsMarkovKernel ν₀] [IsMarkovKernel ν]
    (hν₀ : ∀ᵐ ω ∂P, ν₀ ω = (maximiser u (flow η d v ξ (-a) 0 (H ω) ω) y).prod (Measure.dirac y))
    (hν : ∀ᵐ ω ∂P, ν ω = (maximiser (u + a) (H ω) y).prod (Measure.dirac y))
    {J : Set ℝ} (hJ : MeasurableSet J) (hJ₀ : J ⊆ Ici 0)
    {E : Set Path} (hE : MeasurableSet E) :
    sampledLaw η d v P ξ J 0 u ν₀ (Prod.snd ⁻¹' E) =
      sampledLaw η d v P ξ (Icc (-a) 0 ∪ J) (-a) u ν
        (Prod.snd ⁻¹' (Path.clamp 0 u ⁻¹' E)) := by
  have hl := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  let I := Icc (-a) 0 ∪ J
  have hI : MeasurableSet I := measurableSet_Icc.union hJ
  have hclamp : Measurable (Path.clamp 0 u) :=
    ContinuousMap.measurable_iff_eval.2 fun r => ContinuousMap.measurable_eval (max 0 (min u r))
  rw [sampled_event_eq hξ hd hv hl hJ ν₀ hE, sampled_event_eq hξ hd hv hl hI ν (hE.preimage hclamp)]
  have hcut := stationaryRemoval η d v l hd hv hdl hlt Ω P ξ hξ a u ha hu y H hH hper
    ν₀ ν inferInstance inferInstance hν₀ hν J hJ hJ₀
  refine lintegral_congr_ae ?_
  filter_upwards [hcut] with ω hω
  let c := Real.exp (smoothedHeight (u + a) (H ω) y -
    smoothedHeight u (flow η d v ξ (-a) 0 (H ω) ω) y)
  have hc : 0 < c := Real.exp_pos _
  have hρ : mass η d v ξ J 0 u ν₀ ω = ENNReal.ofReal c * mass η d v ξ I (-a) u ν ω := by
    simpa only [mass_eq_pathMass, Pi.one_def] using hω 1 measurable_one
  have he :
      pathMass η d v ξ J 0 u ν₀ (E.indicator 1) ω =
        ENNReal.ofReal c * pathMass η d v ξ I (-a) u ν ((Path.clamp 0 u ⁻¹' E).indicator 1) ω := by
    have h := hω (E.indicator 1) (measurable_one.indicator hE)
    have heq : (Path.clamp 0 u ⁻¹' E).indicator (1 : Path → ℝ≥0∞) =
        fun X => E.indicator 1 (Path.clamp 0 u X) := by
      funext X
      rfl
    rw [heq]
    exact h
  rw [hρ, he, ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.2 hc).ne')
    (Or.inl ENNReal.ofReal_ne_top)]
  rw [show ∀ x y z : ℝ≥0∞, x⁻¹ * y⁻¹ * (x * z) = (x⁻¹ * x) * (y⁻¹ * z) from
    fun _ _ _ => by ac_rfl,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hc).ne' ENNReal.ofReal_ne_top, one_mul]

/-- The probability of a path event depends on the centered stationary
law and the future noise law. Starting further back on a product space
therefore gives the desired restriction. -/
public theorem extend_stationary_start {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {η : Mollifier} {l : ℝ≥0∞} {ξ : NoiseSpace l → Ω → ℝ}
    (hξ : IsRegularWhiteNoise l ξ P) {d v : ℝ} (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    {μ : Measure Height} [IsProbabilityMeasure μ] (hμ : IsStationaryLaw η d v l μ)
    {H : Ω → Height} (hH : Measurable H) (hmap : P.map H = μ)
    (hin : Indep (MeasurableSpace.comap H inferInstance) (noiseSigma ξ (Ici 0 ×ˢ univ)) P)
    {a u t : ℝ} (ha : 0 < a) (hu : 0 < u) (ht : 0 ≤ t) (htu : t ≤ u) (y : Plane)
    (ν : Kernel Ω (Plane × Plane)) [IsMarkovKernel ν]
    (hν : ∀ᵐ ω ∂P, ν ω = (maximiser u (H ω) y).prod (Measure.dirac y)) :
    let ζ : NoiseSpace l → Height × Ω → ℝ := fun f q => ξ f q.2
    ∀ (κ : Kernel Height (Plane × Plane)) [IsMarkovKernel κ],
      (∀ h : Height, IsPeriodic l h → κ h = (maximiser (u + a) h y).prod (Measure.dirac y)) →
      ∀ E : Set Path, MeasurableSet E →
        sampledLaw η d v P ξ (Icc 0 t) 0 u ν (Prod.snd ⁻¹' E) =
          sampledLaw η d v (μ.prod P) ζ (Icc (-a) t) (-a) u (κ.comap Prod.fst measurable_fst)
            (Prod.snd ⁻¹' (Path.clamp 0 u ⁻¹' E)) := by
  intro ζ κ _ hκ E hE
  let Q := μ.prod P
  let V (q : Height × Ω) := flow η d v ζ (-a) 0 q.1 q
  let U := center l ∘ V
  have hl := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  have hζ := Foundations.StationaryProof.product_noise hξ μ
  have hfst : MeasurePreserving (Prod.fst : Height × Ω → Height) Q μ := measurePreserving_fst
  have hVp : ∀ᵐ q ∂Q, IsPeriodic l ((q : Height × Ω).1) :=
    hfst.quasiMeasurePreserving.ae (hμ.2.1.mono fun _ h => h.1)
  have hV : Measurable V := Foundations.StationaryProof.measurable_random_flow hd hv hdl
    hζ (neg_nonpos.mpr ha.le) measurable_fst
  have hU : Measurable U := (Foundations.StationaryProof.measurable_center hl hlt).comp hV
  have hUlaw : Q.map U = μ :=
    (stationaryInvariance η d v l hd hv hdl hlt μ hμ).1
      _ Q ζ hζ (-a) Prod.fst measurable_fst hfst.map_eq
      (Foundations.StationaryProof.product_indep hξ μ _) 0 (neg_neg_of_pos ha)
  have hVi := product_flow_indep (η := η) (μ := μ) (s := -a) (t := 0)
    (neg_nonpos.mpr ha.le) hd hv hdl hlt hξ (hμ.2.1.mono fun _ h => h.1)
  have hle : MeasurableSpace.comap U inferInstance ≤ MeasurableSpace.comap V inferInstance := by
    change MeasurableSpace.comap (center l ∘ V) inferInstance ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (Foundations.StationaryProof.measurable_center hl hlt).comap_le
  have hUi := indep_of_indep_of_le_left hVi hle
  have hVper : ∀ᵐ q ∂Q, IsPeriodic l (V q) := by
    filter_upwards [hVp, (flowBasic η d v l hd hv hdl hlt _ Q ζ hζ (-a) 0
      (neg_nonpos.mpr ha.le)).2.2.1] with q hq hω
    exact (hω _ hq).1
  have hUper := (Foundations.StationaryProof.start_support hl hlt hμ hU hUlaw).mono fun _ h => h.1
  have hHper := (Foundations.StationaryProof.start_support hl hlt hμ hH hmap).mono fun _ h => h.1
  obtain ⟨κ₀, hκ₀, hκ₀eq⟩ := endpoint_version hl hlt hu y hU hUper
  have hκV : ∀ᵐ q ∂Q, κ₀ q = (maximiser u (V q) y).prod (Measure.dirac y) := by
    filter_upwards [hκ₀eq, hVper] with q hq hp
    rw [hq]
    exact congrArg (fun m : Measure Plane => m.prod (Measure.dirac y))
      (StationaryRemovalProof.maximiser_center hl hlt hu hp y)
  let κ' : Kernel (Height × Ω) (Plane × Plane) := κ.comap Prod.fst measurable_fst
  have hκ' : ∀ᵐ q ∂Q, κ' q = (maximiser (u + a) (q : Height × Ω).1 y).prod (Measure.dirac y) :=
    hVp.mono fun q hq => hκ q.1 hq
  let J := Icc (0 : ℝ) t
  have hJ : MeasurableSet J := measurableSet_Icc
  have hJsub : J ⊆ Icc 0 u := Icc_subset_Icc_right htu
  have hJ₀ : J ⊆ Ici 0 := Icc_subset_Ici_self
  have hn := Regional.noiseSigma_mono (ξ := ξ) (prod_mono hJ₀ (Subset.rfl : (univ : Set Plane) ⊆ univ))
  have hn' := Regional.noiseSigma_mono (ξ := ζ) (prod_mono hJ₀ (Subset.rfl : (univ : Set Plane) ⊆ univ))
  have hν' : ∀ᵐ ω ∂P, ν ω = (maximiser (u - 0) (H ω) y).prod (Measure.dirac y) := by
    simpa only [sub_zero] using hν
  have hκ₀eq' : ∀ᵐ q ∂Q, κ₀ q = (maximiser (u - 0) (U q) y).prod (Measure.dirac y) := by
    simpa only [sub_zero] using hκ₀eq
  obtain ⟨_, _, he⟩ := sampledLawCongrStartLaw η l hlt Ω P ξ hξ _ Q ζ hζ
    d v hd hv hdl 0 u hu J hJ hJsub y H U hH hU (hmap.trans hUlaw.symm) hHper hUper
    (indep_of_indep_of_le_right hin hn) (indep_of_indep_of_le_right hUi hn')
    ν κ₀ inferInstance hκ₀ hν' hκ₀eq'
  let S : Set (Height × (NoiseSpace l → ℝ) × ℝ≥0∞ × Path) :=
    (fun p => p.2.2.2) ⁻¹' E
  have hS : MeasurableSet S := (measurable_snd.comp (measurable_snd.comp measurable_snd)) hE
  have hmf : Measurable (mass η d v ξ J 0 u ν) := by
    rw [mass_eq_pathMass]
    exact Measurability.measurable_pathMass η hd hv hl hξ.measurable_uncurry hJ 0 u ν measurable_one
  have hmg : Measurable (mass η d v ζ J 0 u κ₀) := by
    rw [mass_eq_pathMass]
    exact Measurability.measurable_pathMass η hd hv hl hζ.measurable_uncurry hJ 0 u κ₀ measurable_one
  have hf : Measurable (fun q : Ω × Path =>
      (H q.1, (fun h => ξ (restrictTest (J ×ˢ univ) h) q.1), mass η d v ξ J 0 u ν q.1, q.2)) :=
    (hH.comp measurable_fst).prodMk ((Measurable.of_eval fun h =>
      (hξ.measurable_uncurry.of_uncurry_left (x := restrictTest (J ×ˢ univ) h)).comp
        measurable_fst).prodMk ((hmf.comp measurable_fst).prodMk measurable_snd))
  have hg : Measurable (fun q : (Height × Ω) × Path =>
      (U q.1, (fun h => ζ (restrictTest (J ×ˢ univ) h) q.1), mass η d v ζ J 0 u κ₀ q.1, q.2)) :=
    (hU.comp measurable_fst).prodMk ((Measurable.of_eval fun h =>
      (hζ.measurable_uncurry.of_uncurry_left (x := restrictTest (J ×ˢ univ) h)).comp
        measurable_fst).prodMk ((hmg.comp measurable_fst).prodMk measurable_snd))
  have hproj := congrArg (fun M => M S) he
  rw [Measure.map_apply hf hS, Measure.map_apply hg hS] at hproj
  have hEq : Icc (-a) 0 ∪ J = Icc (-a) t :=
    Icc_union_Icc_eq_Icc (neg_nonpos.mpr ha.le) ht
  change sampledLaw η d v P ξ J 0 u ν (Prod.snd ⁻¹' E) =
    sampledLaw η d v Q ζ J 0 u κ₀ (Prod.snd ⁻¹' E) at hproj
  refine hproj.trans ?_
  rw [← hEq]
  exact sampled_stationary_cut hζ hd hv hdl hlt ha hu y measurable_fst
    hVp κ₀ κ' hκV hκ' hJ hJ₀ hE

end KPZ.LocalisationProof
