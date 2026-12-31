module

public import KPZ.Statements.Foundations.StartTransport
import KPZ.Proofs.Foundations.Locality.Bridge
import all KPZ.Proofs.Foundations.Locality.Series
import all KPZ.Proofs.Foundations.Noise.Limit
import KPZ.Proofs.Foundations.Independence.Restrict
import KPZ.Proofs.Foundations.NoiseLaws.NoiseLaw
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Measurable
import KPZ.Proofs.Foundations.Measurability.Mass
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Foundations.Measurability.Mean
import KPZ.Proofs.Foundations.Measurability.Weight
import KPZ.Proofs.Foundations.Profile.PathProfile
import KPZ.Proofs.Foundations.Profile.Continuity
import KPZ.Proofs.Foundations.Profile.Covariance
import Mathlib.Probability.Independence.Basic
import KPZ.Proofs.Common.Noise

/-!
# Transport of sampled paths between realizations of the start

The change of realization in Steps 6 and 7 of the proof of Lemma 8.11 and in
Step 2 of the proof of Proposition 10.5 (see also Lemma 10.10) factors through the joint law
of the start and the projected noise. The regional series gives one measurable weight
for both realizations, including along bridges with random endpoints.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Foundations

open Measurability

private theorem config_indep {l : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ : NoiseSpace l → Ω → ℝ} {S : Set (ℝ × Plane)} (hS : MeasurableSet S)
    {H : Ω → Height} (hi : Indep (MeasurableSpace.comap H inferInstance) (noiseSigma ξ S) P) :
    IndepFun H (fun ω f => ξ (restrictTest S f) ω) P := by
  have hc : Measurable[noiseSigma ξ S] (fun ω f => ξ (restrictTest S f) ω) := by
    let : MeasurableSpace Ω := noiseSigma ξ S
    refine measurable_pi_iff.2 fun f => measurable_iff_comap_le.2 ?_
    have hz : ∀ᵐ p ∂spaceTimeMeasure l, p ∉ S → restrictTest S f p = 0 := by
      simpa only [restrictTest, (Lp.memLp f).indicator hS, dite_true, NoiseGen.restrictNoise]
        using NoiseGen.restrictNoise_vanishes hS Subset.rfl f
    exact le_iSup₂ (f := fun h _ => MeasurableSpace.comap (ξ h) inferInstance) _ hz
  exact indep_of_indep_of_le_right hi hc.comap_le

private theorem push_base {Ω A X : Type} [MeasurableSpace Ω] [MeasurableSpace A]
    [MeasurableSpace X] (P : Measure Ω) [IsProbabilityMeasure P]
    {j : Ω → A} (hj : Measurable j) (K : Kernel A X) [IsMarkovKernel K]
    (L : Kernel Ω X) [IsMarkovKernel L] (hL : ∀ᵐ ω ∂P, L ω = K (j ω)) :
    (P ⊗ₘ L).map (Prod.map j id) = P.map j ⊗ₘ K := by
  let : IsFiniteMeasure ((P ⊗ₘ L).map (Prod.map j (id : X → X))) := inferInstance
  apply Measure.ext_prod
  intro U V hU hV
  rw [Measure.map_apply (hj.prodMap measurable_id) (hU.prod hV)]
  change (P ⊗ₘ L) ((j ⁻¹' U) ×ˢ V) = (P.map j ⊗ₘ K) (U ×ˢ V)
  rw [Measure.compProd_apply_prod (hj hU) hV, Measure.compProd_apply_prod hU hV,
    setLIntegral_map hU (K.measurable_coe hV) hj]
  exact lintegral_congr_ae (ae_restrict_of_ae (hL.mono fun ω hω => congrArg (fun m => m V) hω))

private theorem push_density {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) {f : A → B} (hf : Measurable f) {g : B → ℝ≥0∞} (hg : Measurable g) :
    (μ.withDensity (g ∘ f)).map f = (μ.map f).withDensity g := by
  ext U hU
  rw [Measure.map_apply hf hU, withDensity_apply _ (hf hU), withDensity_apply _ hU,
    setLIntegral_map hU hg hf]
  rfl

private noncomputable def regionalWeight (η : Mollifier) (d v : ℝ) {l : ℝ≥0∞} (J : Set ℝ)
    (E : Regional.Basis l (J ×ˢ univ)) (q : (NoiseSpace l → ℝ) × Path) : ℝ≥0∞ :=
  ENNReal.ofReal (weight η d v (Noise.seriesVersion E.tests (fun i c => c (E.tests i))) J q.2 q.1)

private theorem measurable_regionalWeight (η : Mollifier) {l : ℝ≥0∞} {d v : ℝ}
    (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l) {J : Set ℝ} (hI : MeasurableSet J)
    (hb : Bornology.IsBounded J) (E : Regional.Basis l (J ×ˢ univ)) :
    Measurable (regionalWeight η d v J E) := by
  let ζ (i : ℕ) (c : NoiseSpace l → ℝ) := c (E.tests i)
  have hz : Measurable (Function.uncurry (Noise.seriesVersion E.tests ζ)) :=
    Noise.measurable_seriesVersion E.tests (fun i => measurable_pi_apply (E.tests i))
  have hw := measurable_weight η hd hv hl hz hI hb
  change Measurable (ENNReal.ofReal ∘
    (fun p : Path × (NoiseSpace l → ℝ) =>
      weight η d v (Noise.seriesVersion E.tests ζ) J p.1 p.2) ∘ Prod.swap)
  exact ENNReal.measurable_ofReal.comp
    (hw.comp (measurable_swap (α := NoiseSpace l → ℝ) (β := Path)))

private theorem regionalWeight_eq_series (η : Mollifier) {l : ℝ≥0∞} {d v : ℝ}
    {J : Set ℝ} (hI : MeasurableSet J) (E : Regional.Basis l (J ×ˢ univ))
    {Ω : Type} (ξ : NoiseSpace l → Ω → ℝ) (ω : Ω) (X : Path) :
    regionalWeight η d v J E ((fun f => ξ (restrictTest (J ×ˢ univ) f) ω), X) =
      ENNReal.ofReal (weight η d v (E.series ξ) J X ω) := by
  have he (i : ℕ) := KPZ.restrictTest_eq_of_supported (hI.prod MeasurableSet.univ) (E.vanishes i)
  unfold regionalWeight weight Regional.Basis.series
  unfold Noise.seriesVersion Noise.seriesPartial
  simp only [Function.comp_apply, he]

private theorem profile_supported (η : Mollifier) {l : ℝ≥0∞} {d v : ℝ}
    (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l) {J : Set ℝ} (hI : MeasurableSet J)
    (hb : volume J < ⊤) (X : Path) :
    ∀ᵐ p ∂spaceTimeMeasure l, p ∉ J ×ˢ (univ : Set Plane) → KPZ.pathProfile η d v l J X p = 0 := by
  filter_upwards [Profile.ae_profile_eq η hd hv hl hI hb X] with p hp hout
  have hn : p.1 ∉ J := fun hi => hout ⟨hi, mem_univ _⟩
  rw [hp, pathProfileFun, indicator_of_notMem hn, mul_zero, zero_mul]

/-- Pass from simultaneous endpoint identities at each centered bridge to a random mixture. -/
private theorem ae_bridge_sections {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (ν : Kernel Ω (Plane × Plane)) [IsMarkovKernel ν]
    {s u : ℝ} {Q : Ω × Path → Prop} (hQ : MeasurableSet {q | Q q})
    (h : ∀ b : C(unitInterval, Plane), ∀ᵐ ω ∂P, ∀ z : Plane × Plane,
      Q (ω, bridgePath s u z.1 z.2 b)) :
    ∀ᵐ ω ∂P, ∀ᵐ X ∂(bridgeKernel s u ∘ₖ ν) ω, Q (ω, X) := by
  let F (q : (Ω × (Plane × Plane)) × C(unitInterval, Plane)) : Ω × Path :=
    (q.1.1, bridgePath s u q.1.2.1 q.1.2.2 q.2)
  have hF : Measurable F := measurable_fst.fst.prodMk
    ((measurable_bridgePath s u).comp (measurable_fst.snd.prodMk measurable_snd))
  have hb (b : C(unitInterval, Plane)) : ∀ᵐ q ∂(P ⊗ₘ ν), Q (F (q, b)) := by
    apply Measure.ae_compProd_of_ae_ae (hF.comp measurable_prodMk_right hQ)
    filter_upwards [h b] with ω hω
    exact Eventually.of_forall hω
  have hq : ∀ᵐ q ∂(P ⊗ₘ ν), ∀ᵐ b ∂stdBridge, Q (F (q, b)) :=
    (Measure.ae_ae_comm (p := fun q b => Q (F (q, b))) (hF hQ)).2 (Eventually.of_forall hb)
  filter_upwards [Measure.ae_ae_of_ae_compProd hq] with ω hω
  apply (Kernel.ae_comp_iff (measurable_prodMk_left hQ)).2
  filter_upwards [hω] with z hz
  have hm : Measurable (bridgePath s u z.1 z.2) :=
    (measurable_bridgePath s u).comp (measurable_prodMk_left (x := z))
  rw [bridgeKernel_apply, bridge]
  exact (ae_map_iff hm.aemeasurable (measurable_prodMk_left hQ)).2 hz

private theorem ae_regionalWeight (η : Mollifier) {l : ℝ≥0∞} {d v : ℝ}
    (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l) {J : Set ℝ} (hI : MeasurableSet J)
    (hb : Bornology.IsBounded J) (E : Regional.Basis l (J ×ˢ univ))
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsRegularWhiteNoise l ξ P)
    (s u : ℝ) (ν : Kernel Ω (Plane × Plane)) [IsMarkovKernel ν] :
    ∀ᵐ ω ∂P, ∀ᵐ X ∂(bridgeKernel s u ∘ₖ ν) ω,
      ENNReal.ofReal (weight η d v ξ J X ω) =
        regionalWeight η d v J E ((fun f => ξ (restrictTest (J ×ˢ univ) f) ω), X) := by
  let c (ω : Ω) (f : NoiseSpace l) := ξ (restrictTest (J ×ˢ univ) f) ω
  have hc : Measurable c := measurable_pi_iff.2 fun _ => hξ.measurable_uncurry.of_uncurry_left
  have hw := ((measurable_weight η hd hv hl hξ.measurable_uncurry hI hb).ennreal_ofReal).comp
    measurable_swap
  have hg := (measurable_regionalWeight η hd hv hl hI hb E).comp
    (hc.prodMap (measurable_id (α := Path)))
  apply ae_bridge_sections ν (measurableSet_eq_fun hw hg)
  intro B
  obtain ⟨_, _, _, _, hSmooth⟩ := pathProfile η d v l hd hv hl J hI hb.measure_lt_top
  have hs := E.ae_series_eq_of_smooth hξ (hSmooth s u B) (A := univ)
    (fun z _ => profile_supported η hd hv hl hI hb.measure_lt_top (bridgePath s u z.1 z.2 B))
  filter_upwards [hs] with ω hω z
  change ENNReal.ofReal (weight η d v ξ J (bridgePath s u z.1 z.2 B) ω) =
    regionalWeight η d v J E (c ω, bridgePath s u z.1 z.2 B)
  rw [regionalWeight_eq_series η hI E ξ ω, weight, weight, hω z (mem_univ _)]

/-- Averaging first over the independent noise gives a mean normalizer of one. -/
private theorem normalizer_mean {A C X : Type} [MeasurableSpace A] [MeasurableSpace C]
    [MeasurableSpace X] (μ : Measure A) (ρ : Measure C) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ρ] (K : Kernel A X) [IsMarkovKernel K]
    {W : C × X → ℝ≥0∞} (hW : Measurable W) (hm : ∀ X, ∫⁻ c, W (c, X) ∂ρ = 1) :
    (∫⁻ p, (∫⁻ X, W (p.2, X) ∂K p.1) ∂μ.prod ρ) = 1 := by
  let L : Kernel (A × C) X := K.comap Prod.fst measurable_fst
  have hh : Measurable (fun p : A × C => ∫⁻ X, W (p.2, X) ∂K p.1) := by
    have h := (hW.comp (measurable_fst.snd.prodMk measurable_snd)).lintegral_kernel_prod_right'
      (κ := L)
    simpa only [L, Kernel.comap_apply, Function.comp_apply] using h
  rw [lintegral_prod _ hh.aemeasurable]
  have h (a : A) : (∫⁻ c, ∫⁻ X, W (c, X) ∂K a ∂ρ) = 1 := by
    have hw : AEMeasurable (Function.uncurry (fun c x => W (c, x))) (ρ.prod (K a)) :=
      hW.aemeasurable
    rw [lintegral_lintegral_swap hw]
    simp only [hm, lintegral_const, measure_univ, mul_one]
  simp only [h, lintegral_const, measure_univ, mul_one]

private theorem normalized_probability {A X : Type} [MeasurableSpace A] [MeasurableSpace X]
    (μ : Measure A) [IsProbabilityMeasure μ] (K : Kernel A X) [IsMarkovKernel K]
    {W : A × X → ℝ≥0∞} (hW : Measurable W) (hp : ∀ q, W q ≠ 0)
    (ht : ∫⁻ a, (∫⁻ x, W (a, x) ∂K a) ∂μ = 1) :
    IsProbabilityMeasure ((μ ⊗ₘ K).withDensity
      (fun p => (∫⁻ x, W (p.1, x) ∂K p.1)⁻¹ * W p)) := by
  let N (a : A) := ∫⁻ x, W (a, x) ∂K a
  have hN : Measurable N := hW.lintegral_kernel_prod_right'
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hd : Measurable (fun p : A × X => (N p.1)⁻¹ * W p) :=
    (hN.comp measurable_fst).inv.mul hW
  change (∫⁻ p, (N p.1)⁻¹ * W p ∂μ ⊗ₘ K) = 1
  rw [Measure.lintegral_compProd hd]
  have hfin : ∀ᵐ a ∂μ, N a < ⊤ := ae_lt_top hN (ht.trans_ne ENNReal.one_ne_top)
  trans ∫⁻ _ : A, (1 : ℝ≥0∞) ∂μ
  · apply lintegral_congr_ae
    filter_upwards [hfin] with a ha
    have hs : Measurable (fun x => W (a, x)) := hW.comp measurable_prodMk_left
    have hpos : N a ≠ 0 := by
      have hsupp : Function.support (fun x => W (a, x)) = univ :=
        eq_univ_of_forall (fun x => hp (a, x))
      exact ((lintegral_pos_iff_support hs).2 (by rw [hsupp, measure_univ]; exact zero_lt_one)).ne'
    rw [lintegral_const_mul _ hs]
    exact ENNReal.inv_mul_cancel hpos ha.ne
  · simp

private theorem measurable_start_mass {l : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω]
    {ξ : NoiseSpace l → Ω → ℝ} (η : Mollifier) {d v : ℝ}
    (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l) (hξ : Measurable (Function.uncurry ξ))
    {J : Set ℝ} (hJ : MeasurableSet J) (s u : ℝ)
    (ν : Kernel Ω (Plane × Plane)) [IsMarkovKernel ν] :
    Measurable (mass η d v ξ J s u ν) := by
  have he : mass η d v ξ J s u ν = pathMass η d v ξ J s u ν (fun _ => 1) := by
    funext ω
    simp only [mass, pathMass, one_mul]
  rw [he]
  exact measurable_pathMass η hd hv hl hξ hJ s u ν measurable_const

/-- Push the raw bridge mixture forward, then replace its density by the common version. -/
private theorem sampled_transport {l : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ}
    (hξ : IsRegularWhiteNoise l ξ P) (η : Mollifier) {d v : ℝ}
    (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l) {s u : ℝ} {J : Set ℝ}
    (hJ : MeasurableSet J) (hJu : J ⊆ Icc s u) (E : Regional.Basis l (J ×ˢ univ))
    {H : Ω → Height} (hH : Measurable H) (ν : Kernel Ω (Plane × Plane)) [IsMarkovKernel ν]
    (K : Kernel Height Path) [IsMarkovKernel K]
    (hK : ∀ᵐ ω ∂P, (bridgeKernel s u ∘ₖ ν) ω = K (H ω)) :
    let c (ω : Ω) (f : NoiseSpace l) := ξ (restrictTest (J ×ˢ univ) f) ω
    let j (ω : Ω) := (H ω, c ω)
    let L := K.comap (Prod.fst : Height × (NoiseSpace l → ℝ) → Height) measurable_fst
    let W (q : (Height × (NoiseSpace l → ℝ)) × Path) := regionalWeight η d v J E (q.1.2, q.2)
    let M (p : Height × (NoiseSpace l → ℝ)) := ∫⁻ X, W (p, X) ∂L p
    let φ (q : Ω × Path) := (H q.1, c q.1, mass η d v ξ J s u ν q.1, q.2)
    let ψ (q : (Height × (NoiseSpace l → ℝ)) × Path) := (q.1.1, q.1.2, M q.1, q.2)
    (sampledLaw η d v P ξ J s u ν).map φ =
      (((P.map j) ⊗ₘ L).withDensity (fun q => (M q.1)⁻¹ * W q)).map ψ := by
  intro c j L W M φ ψ
  let B : Kernel Ω Path := bridgeKernel s u ∘ₖ ν
  let f : Ω × Path → (Height × (NoiseSpace l → ℝ)) × Path := Prod.map j id
  have hb := (Metric.isBounded_Icc s u).subset hJu
  have hrestrict : J ∩ Icc s u = J := inter_eq_left.mpr hJu
  have hc : Measurable c := measurable_pi_iff.2 fun _ => hξ.measurable_uncurry.of_uncurry_left
  have hj : Measurable j := hH.prodMk hc
  have hf : Measurable f := hj.prodMap measurable_id
  have hW : Measurable W := (measurable_regionalWeight η hd hv hl hJ hb E).comp
    (measurable_fst.snd.prodMk measurable_snd)
  have hM : Measurable M := hW.lintegral_kernel_prod_right'
  have hψ : Measurable ψ := measurable_fst.fst.prodMk
    (measurable_fst.snd.prodMk ((hM.comp measurable_fst).prodMk measurable_snd))
  let U (q : Ω × Path) := ENNReal.ofReal (weight η d v ξ J q.2 q.1)
  have hU : Measurable U := by
    change Measurable (ENNReal.ofReal ∘ (fun p : Path × Ω => weight η d v ξ J p.1 p.2) ∘
      Prod.swap)
    exact ENNReal.measurable_ofReal.comp
      ((measurable_weight η hd hv hl hξ.measurable_uncurry hJ hb).comp measurable_swap)
  have hEq := ae_regionalWeight η hd hv hl hJ hb E hξ s u ν
  have hmass (ω : Ω) : mass η d v ξ J s u ν ω = ∫⁻ X, U (ω, X) ∂B ω := by
    have hm : Measurable (fun X => U (ω, X)) := hU.comp measurable_prodMk_left
    change mass η d v ξ J s u ν ω = ∫⁻ X, U (ω, X) ∂(bridgeKernel s u ∘ₖ ν) ω
    rw [Kernel.lintegral_comp _ _ _ hm]
    simp only [mass, hrestrict, U, bridgeKernel_apply]
  have hmEq : ∀ᵐ ω ∂P, mass η d v ξ J s u ν ω = M (j ω) := by
    filter_upwards [hK, hEq] with ω hKω hEqω
    rw [hmass, lintegral_congr_ae hEqω]
    change (∫⁻ X, regionalWeight η d v J E (c ω, X) ∂B ω) =
      ∫⁻ X, regionalWeight η d v J E (c ω, X) ∂K (H ω)
    rw [show B ω = K (H ω) from hKω]
  let D (q : (Height × (NoiseSpace l → ℝ)) × Path) := (M q.1)⁻¹ * W q
  have hD : Measurable D := (hM.comp measurable_fst).inv.mul hW
  have hraw := measurable_start_mass η hd hv hl hξ.measurable_uncurry hJ s u ν
  have hdensity : (fun q : Ω × Path => (mass η d v ξ J s u ν q.1)⁻¹ * U q)
      =ᵐ[P ⊗ₘ B] D ∘ f := by
    apply Measure.ae_compProd_of_ae_ae
      (measurableSet_eq_fun ((hraw.comp measurable_fst).inv.mul hU) (hD.comp hf))
    filter_upwards [hmEq, hEq] with ω hω hw
    filter_upwards [hw] with X hX
    change (mass η d v ξ J s u ν ω)⁻¹ * U (ω, X) = (M (j ω))⁻¹ * W (j ω, X)
    rw [hω]
    exact congrArg ((M (j ω))⁻¹ * ·) hX
  have hmap : (sampledLaw η d v P ξ J s u ν).map f =
      (P.map j ⊗ₘ L).withDensity D := by
    rw [sampledLaw, hrestrict]
    change ((P ⊗ₘ B).withDensity (fun q => (mass η d v ξ J s u ν q.1)⁻¹ * U q)).map f = _
    rw [withDensity_congr_ae hdensity, push_density _ hf hD, push_base P hj L B hK]
  have hmaps : φ =ᵐ[sampledLaw η d v P ξ J s u ν] ψ ∘ f := by
    have h : ∀ᵐ q ∂(P ⊗ₘ B), mass η d v ξ J s u ν q.1 = M (j q.1) :=
      Measure.ae_compProd_of_ae_ae
        (measurableSet_eq_fun (hraw.comp measurable_fst) (hM.comp (hj.comp measurable_fst)))
        (hmEq.mono fun _ hw => Eventually.of_forall fun _ => hw)
    unfold sampledLaw
    rw [hrestrict]
    exact (h.filter_mono (withDensity_absolutelyContinuous _ _).ae_le).mono fun q hq =>
      congrArg (fun m => (H q.1, c q.1, m, q.2)) hq
  rw [Measure.map_congr hmaps, ← Measure.map_map hψ hf, hmap]

private theorem bridge_reference {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {H : Ω → Height} {s u : ℝ} {y : Plane}
    (K : Kernel Height Plane) [IsMarkovKernel K] (ν : Kernel Ω (Plane × Plane)) [IsMarkovKernel ν]
    (hν : ∀ᵐ ω ∂P, ν ω = (maximiser (u - s) (H ω) y).prod (Measure.dirac y))
    (hK : ∀ᵐ ω ∂P, K (H ω) = maximiser (u - s) (H ω) y) :
    let B := bridgeKernel s u ∘ₖ (K ×ₖ Kernel.const Height (Measure.dirac y))
    ∀ᵐ ω ∂P, (bridgeKernel s u ∘ₖ ν) ω = B (H ω) := by
  intro B
  filter_upwards [hν, hK] with ω hνω hKω
  ext A hA
  simp only [B, Kernel.comp_apply' _ _ _ hA, Kernel.prod_apply, Kernel.const_apply, hνω, hKω]

public theorem sampledLawCongrStartLaw : SampledLawCongrStartLaw.Stmt := by
  intro η l hlt Ω _ P _ ξ hξ Ω' _ P' _ ξ' hξ' d v hd hv hdl s u hsu J hJ hJu y H H'
    hH hH' hHeq hper hper' S hi hi' ν ν' hν hν' hνeq hνeq'
  let := hν
  let := hν'
  let c (ω : Ω) (f : NoiseSpace l) := ξ (restrictTest S f) ω
  let c' (ω : Ω') (f : NoiseSpace l) := ξ' (restrictTest S f) ω
  have hc : Measurable c := measurable_pi_iff.2 fun _ => hξ.measurable_uncurry.of_uncurry_left
  have hc' : Measurable c' := measurable_pi_iff.2 fun _ => hξ'.measurable_uncurry.of_uncurry_left
  let R (c : NoiseSpace l → ℝ) (f : NoiseSpace l) := c (restrictTest S f)
  have hR : Measurable R := measurable_pi_iff.2 fun f => measurable_pi_apply (restrictTest S f)
  have hceq : P.map c = P'.map c' := by
    have hm : Measurable (fun ω (h : NoiseSpace l) => ξ h ω) :=
      measurable_pi_iff.2 fun _ => hξ.measurable_uncurry.of_uncurry_left
    have hm' : Measurable (fun ω (h : NoiseSpace l) => ξ' h ω) :=
      measurable_pi_iff.2 fun _ => hξ'.measurable_uncurry.of_uncurry_left
    change P.map (R ∘ (fun ω h => ξ h ω)) = P'.map (R ∘ (fun ω h => ξ' h ω))
    rw [← Measure.map_map hR hm, ← Measure.map_map hR hm',
      noiseLaw l Ω P ξ hξ.toIsWhiteNoise Ω' P' ξ' hξ'.toIsWhiteNoise]
  have hj : P.map (fun ω => (H ω, c ω)) = (P.map H).prod (P.map c) :=
    (config_indep (hJ.prod MeasurableSet.univ) hi).map_prod_eq_prod_map_map hH.aemeasurable
      hc.aemeasurable
  have hj' : P'.map (fun ω => (H' ω, c' ω)) = (P'.map H').prod (P'.map c') :=
    (config_indep (hJ.prod MeasurableSet.univ) hi').map_prod_eq_prod_map_map hH'.aemeasurable
      hc'.aemeasurable
  have hl := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  obtain ⟨K, hK, hKmax⟩ := maximiserMeasurable.2.2.2 (u - s) (sub_pos.mpr hsu) l hl hlt y
  let := hK
  let B := bridgeKernel s u ∘ₖ (K ×ₖ Kernel.const Height (Measure.dirac y))
  have hB := bridge_reference K ν hνeq (hper.mono fun ω hω => hKmax (H ω) hω)
  have hB' := bridge_reference K ν' hνeq' (hper'.mono fun ω hω => hKmax (H' ω) hω)
  obtain ⟨E⟩ := Regional.basis_nonempty (l := l) (J ×ˢ (univ : Set Plane))
  have ht := sampled_transport hξ η hd hv hl hJ hJu E hH ν B hB
  have ht' := sampled_transport hξ' η hd hv hl hJ hJu E hH' ν' B hB'
  dsimp only at ht ht'
  have heq : P.map (fun ω => (H ω, c ω)) = P'.map (fun ω => (H' ω, c' ω)) := by
    rw [hj, hj', hHeq, hceq]
  have hlaw := ht.trans ((by rw [heq] : _ = _).trans ht'.symm)
  have hm₀ := measurable_start_mass η hd hv hl hξ.measurable_uncurry hJ s u ν
  have hm₀' := measurable_start_mass η hd hv hl hξ'.measurable_uncurry hJ s u ν'
  have hφ : Measurable (fun q : Ω × Path => (H q.1, c q.1, mass η d v ξ J s u ν q.1, q.2)) :=
    (hH.comp measurable_fst).prodMk ((hc.comp measurable_fst).prodMk
      ((hm₀.comp measurable_fst).prodMk measurable_snd))
  have hφ' : Measurable (fun q : Ω' × Path =>
      (H' q.1, c' q.1, mass η d v ξ' J s u ν' q.1, q.2)) :=
    (hH'.comp measurable_fst).prodMk ((hc'.comp measurable_fst).prodMk
      ((hm₀'.comp measurable_fst).prodMk measurable_snd))
  have hp₁ : IsProbabilityMeasure (sampledLaw η d v P ξ J s u ν) := by
    let L : Kernel (Height × (NoiseSpace l → ℝ)) Path := B.comap Prod.fst measurable_fst
    let W (q : (Height × (NoiseSpace l → ℝ)) × Path) := regionalWeight η d v J E (q.1.2, q.2)
    let M (q : Height × (NoiseSpace l → ℝ)) := ∫⁻ X, W (q, X) ∂L q
    let μ := P.map H
    let ρ := P.map c
    let : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hH.aemeasurable).2 inferInstance
    let : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff hc.aemeasurable).2 inferInstance
    have hb := (Metric.isBounded_Icc s u).subset hJu
    have hW₀ := measurable_regionalWeight η hd hv hl hJ hb E
    have hW : Measurable W := hW₀.comp (measurable_fst.snd.prodMk measurable_snd)
    have hm (X : Path) : ∫⁻ a, regionalWeight η d v J E (a, X) ∂ρ = 1 := by
      have hs : Measurable (fun a => regionalWeight η d v J E (a, X)) :=
        hW₀.comp measurable_prodMk_right
      change (∫⁻ a, regionalWeight η d v J E (a, X) ∂P.map c) = 1
      rw [lintegral_map hs hc]
      refine Eq.trans (lintegral_congr_ae ?_) (lintegral_weight η hd hv hdl hξ.toIsWhiteNoise
        hJ hb.measure_lt_top X)
      filter_upwards [E.series_ae_eq hξ.toIsWhiteNoise
        (profile_supported η hd hv hl hJ hb.measure_lt_top X)] with ω hω
      rw [regionalWeight_eq_series η hJ E ξ ω, weight, weight, hω]
    have hn : ∫⁻ q, M q ∂μ.prod ρ = 1 := normalizer_mean μ ρ B hW₀ hm
    have hp : ∀ q, W q ≠ 0 := fun _ => (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
    let law := (μ.prod ρ ⊗ₘ L).withDensity (fun q => (M q.1)⁻¹ * W q)
    let : IsProbabilityMeasure law := normalized_probability (μ.prod ρ) L hW hp hn
    have hM : Measurable M := hW.lintegral_kernel_prod_right'
    have hψ : Measurable (fun q : (Height × (NoiseSpace l → ℝ)) × Path =>
        (q.1.1, q.1.2, M q.1, q.2)) :=
      measurable_fst.fst.prodMk (measurable_fst.snd.prodMk
        ((hM.comp measurable_fst).prodMk measurable_snd))
    have hprob := (Measure.isProbabilityMeasure_map_iff (μ := law) hψ.aemeasurable).2 inferInstance
    rw [hj] at ht
    apply (Measure.isProbabilityMeasure_map_iff hφ.aemeasurable).1
    rw [ht]
    exact hprob
  refine ⟨hp₁, (Measure.isProbabilityMeasure_map_iff hφ'.aemeasurable).1 ?_, hlaw⟩
  rw [← hlaw]
  exact (Measure.isProbabilityMeasure_map_iff hφ.aemeasurable).2 hp₁

end KPZ.Foundations
