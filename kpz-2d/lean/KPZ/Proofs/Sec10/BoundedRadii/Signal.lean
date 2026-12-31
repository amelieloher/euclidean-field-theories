module

public import KPZ.Statements.Sec10.Defs.Covariance
public import KPZ.Defs.StationaryLaw
public import KPZ.Defs.ValueAlong
public import KPZ.Statements.Window
import KPZ.Proofs.Sec10.BoundedRadii.Geometry
import KPZ.Proofs.Sec10.BoundedRadii.Variance
import KPZ.Proofs.Closed.LocalTest
import KPZ.Proofs.Closed.FoundationsFlowMass
import KPZ.Proofs.Closed.FoundationsFlowBasic
import KPZ.Proofs.Foundations.Flow.Stationary.Tools
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Measurable
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Foundations.Locality.Series
import KPZ.Proofs.Foundations.Measurability.Weight
import KPZ.Proofs.Foundations.NoiseLaws.NoiseIndependence
import KPZ.Proofs.Sec08.StationaryRemoval.Laws
import KPZ.Proofs.Sec10.Represent.Congr
import Mathlib.MeasureTheory.Function.FactorsThrough

/-! The local test on the first unit of the future, as in the proof of Lemma 10.10. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.BoundedRadiiProof

open Foundations Foundations.Measurability

private theorem indep_exterior {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {l : ℝ≥0∞} {ξ : NoiseSpace l → Ω → ℝ}
    (hξ : IsWhiteNoise l ξ P) (S : Set (ℝ × Plane)) :
    Indep (noiseSigma ξ Sᶜ) (noiseSigma ξ S) P := by
  let R : Bool → Set (ℝ × Plane) := fun b => if b then S else Sᶜ
  apply (noiseIndependence l Ω P ξ hξ R ?_).indep Bool.false_ne_true
  intro i j hij
  cases i <;> cases j <;> simp_all [R]

private theorem active_interval (T : ℝ) : IsActiveSet (Icc 0 T) := by
  classical
  refine ⟨{Icc 0 T}, ?_, by simp⟩
  intro I hI
  obtain rfl : I = Icc 0 T := Finset.mem_singleton.1 hI
  exact ⟨ordConnected_Icc, isCompact_Icc.isBounded⟩

private theorem mass_from_flow {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {l : ℝ≥0∞} {ξ : NoiseSpace l → Ω → ℝ}
    (η : Mollifier) {d v T : ℝ} (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P) (hT : 0 < T)
    (H : Ω → Height) (hper : ∀ᵐ ω ∂P, IsPeriodic l (H ω))
    (ν : Kernel Ω (Plane × Plane))
    (hν : ∀ᵐ ω ∂P, ν ω = (maximiser (T + T) (H ω) 0).prod (Measure.dirac 0)) :
    mass η d v ξ (Icc 0 T) 0 (T + T) ν =ᵐ[P]
      fun ω => ENNReal.ofReal (Real.exp (smoothedHeight T (flow η d v ξ 0 T (H ω) ω) 0 -
        smoothedHeight (T + T) (H ω) 0)) := by
  have hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  have hsub : Icc (0 : ℝ) T ⊆ Icc 0 (T + T) :=
    Icc_subset_Icc le_rfl (le_add_of_nonneg_right hT.le)
  have he := flowMass η d v l hd hv hdl hlt Ω P ξ hξ 0 T T hT hT 0
  have hflow := (flowBasic η d v l hd hv hdl hlt Ω P ξ hξ 0 T hT.le).2.2.1
  filter_upwards [hν, hper, he, hflow] with ω hνω hp hf hF
  obtain ⟨κ, hκ, hκeq⟩ := maximiserMeasurable.2.2.2 T hT l hl hlt (0 : Plane)
  let := hκ
  let : IsProbabilityMeasure (maximiser T (flow η d v ξ 0 T (H ω) ω) 0) := by
    rw [← hκeq _ ((hF _ hp).1)]
    infer_instance
  have hm := hf (H ω) hp (fun _ => 1) measurable_const
  have hw : Measurable (fun X => ENNReal.ofReal (weight η d v ξ (Icc 0 T) X ω)) :=
    (Measurability.measurable_weight_path η hd hv hl hξ.measurable_uncurry
      measurableSet_Icc isCompact_Icc.isBounded ω).ennreal_ofReal
  let g (z : Plane × Plane) :=
    ∫⁻ X, ENNReal.ofReal (weight η d v ξ (Icc 0 T) X ω) ∂bridge 0 (T + T) z.1 z.2
  have hg : Measurable g := by
    simpa only [g, bridgeKernel_apply] using hw.lintegral_kernel (κ := bridgeKernel 0 (T + T))
  change (∫⁻ z, (∫⁻ X, ENNReal.ofReal (weight η d v ξ (Icc 0 T ∩ Icc 0 (T + T)) X ω)
    ∂bridge 0 (T + T) z.1 z.2) ∂ν ω) = _
  rw [inter_eq_left.mpr hsub, hνω]
  change (∫⁻ z, g z ∂(maximiser (T + T) (H ω) 0).prod (Measure.dirac 0)) = _
  rw [lintegral_prod _ hg.aemeasurable]
  have hgdirac (x : Plane) :
      (∫⁻ y, g (x, y) ∂Measure.dirac 0) = g (x, 0) :=
    lintegral_dirac' _ (hg.comp (measurable_const.prodMk measurable_id))
  simp_rw [hgdirac]
  simpa only [g, sub_zero, lintegral_const, measure_univ, mul_one, one_mul] using hm.symm

private theorem match_measurable {Ω : Type} [MeasurableSpace Ω]
    (B : Finset ((Fin 2 → ℤ) × (Fin 2 → ℤ))) :
    MeasurableSet {p : Ω × Path | ∃ i ∈ B,
      ‖(4 : ℝ)⁻¹ • ((3 : ℝ) • p.2 (1 / 4) + p.2 (3 / 4)) - latticePoint i.1‖ ≤ 1 ∧
      ‖(2 : ℝ) • (p.2 (3 / 4) - p.2 (1 / 4)) - latticePoint i.2‖ ≤ 1} := by
  classical
  let y (p : Ω × Path) : Plane := p.2 (1 / 4)
  let z (p : Ω × Path) : Plane := p.2 (3 / 4)
  let a (p : Ω × Path) : Plane := (4 : ℝ)⁻¹ • ((3 : ℝ) • y p + z p)
  let b (p : Ω × Path) : Plane := (2 : ℝ) • (z p - y p)
  have hy : Measurable y := (ContinuousMap.measurable_eval _).comp measurable_snd
  have hz : Measurable z := (ContinuousMap.measurable_eval _).comp measurable_snd
  have ha : Measurable a := ((hy.const_smul (3 : ℝ)).add hz).const_smul (4 : ℝ)⁻¹
  have hb : Measurable b := (hz.sub hy).const_smul (2 : ℝ)
  let E (i : (Fin 2 → ℤ) × (Fin 2 → ℤ)) :=
    {p : Ω × Path | ‖a p - latticePoint i.1‖ ≤ 1 ∧ ‖b p - latticePoint i.2‖ ≤ 1}
  change MeasurableSet {p | ∃ i ∈ B, p ∈ E i}
  rw [show {p | ∃ i ∈ B, p ∈ E i} = ⋃ i ∈ B, E i by
    ext p
    simp only [mem_ofPred_eq, mem_iUnion, exists_prop]]
  refine Finset.measurableSet_biUnion B fun i _ => ?_
  exact (measurableSet_le (ha.sub_const _).norm measurable_const).inter
    (measurableSet_le (hb.sub_const _).norm measurable_const)

/-- A bounded escape radius on the first unit gives a uniform positive diagonal covariance. -/
public theorem covariance_signal (η : Mollifier) (Cw D : ℝ) (hw₁ : 1 ≤ Cw) :
    ∃ c : ℝ, 0 < c ∧
    ∀ {l : ℝ≥0∞}, 8 ≤ l → l < ⊤ → 4 * (D + 1) ≤ l.toReal →
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {ξ : NoiseSpace l → Ω → ℝ}, IsRegularWhiteNoise l ξ P →
    ∀ {d v : ℝ}, TwoSidedWindow Cw d v → ENNReal.ofReal d ≤ l →
    ∀ {μ : Measure Height}, IsStationaryLaw η d v l μ →
    ∀ {T : ℝ}, 1 ≤ T →
    let ζ : NoiseSpace l → Height × Ω → ℝ := fun f q => ξ f q.2
    let V := fun q : Height × Ω => smoothedHeight T (flow η d v ξ 0 T q.1 q.2) 0
    MemLp V 2 (μ.prod P) →
    MemLp (fun q => V q - smoothedHeight (T + T) q.1 0) 2 (μ.prod P) →
    Integrable (fun h => cov[fun ω => V (h, ω), fun ω => V (h, ω); P]) μ →
    (∃ ν : Kernel (Height × Ω) (Plane × Plane), IsMarkovKernel ν ∧
      (∀ᵐ q ∂(μ.prod P), ν q = (maximiser (T + T) q.1 0).prod (Measure.dirac 0)) ∧
      let S := sampledLaw η d v (μ.prod P) ζ (Icc 0 T) 0 (T + T) ν
      IsProbabilityMeasure S ∧
      S {q | ∃ s ∈ Icc 0 (T + T), D < ‖q.2 s‖} ≤ ENNReal.ofReal (1 / 2)) →
    c ≤ stationaryMeanCovariance η d v μ P ξ T T 0 0 := by
  classical
  obtain ⟨B, hsep, hmatch⟩ := exists_testList D
  obtain ⟨C, c, hC, hc, htest⟩ := localTest η Cw hw₁
  let b := 1 + C * (B.card : ℝ) * (B.card : ℝ) ^ 2
  let q := c * (1 / 2 : ℝ) ^ 4
  have hb : 0 < b := by positivity
  have hq : 0 < q := by positivity
  refine ⟨q ^ 2 / b, by positivity, ?_⟩
  intro l hl hlt hlD Ω _ P _ ξ hξ d v hw hdl μ hμ T hT ζ V hV₂ hVdiff hcov hlocal
  let : IsProbabilityMeasure μ := hμ.1
  let Q := μ.prod P
  have hζ : IsRegularWhiteNoise l ζ Q := StationaryProof.product_noise hξ μ
  have hl₀ := (ENNReal.ofReal_pos.mpr hw.d_pos).trans_le hdl
  have hT₀ := zero_lt_one.trans_le hT
  have hS : 0 < T + T := add_pos hT₀ hT₀
  let H : Height × Ω → Height := Prod.fst
  have hper : ∀ᵐ p ∂Q, IsPeriodic l (H p) :=
    (measurePreserving_fst (μ := μ) (ν := P)).quasiMeasurePreserving.ae (hμ.2.1.mono fun _ h => h.1)
  obtain ⟨κ, hκ, hκeq⟩ := maximiserMeasurable.2.2.2 (T + T) hS l hl₀ hlt (0 : Plane)
  let := hκ
  let ν₀ : Kernel Height (Plane × Plane) := κ ×ₖ Kernel.const Height (Measure.dirac (0 : Plane))
  let ν : Kernel (Height × Ω) (Plane × Plane) := ν₀.comap H measurable_fst
  have hν : ∀ᵐ p ∂Q, ν p = (maximiser (T + T) (H p) 0).prod (Measure.dirac 0) := by
    filter_upwards [hper] with p hp
    simp only [ν, ν₀, Kernel.comap_apply, Kernel.prod_apply, Kernel.const_apply, hκeq _ hp]
  obtain ⟨ν', hν'm, hν', hS', hloc⟩ := hlocal
  let S := sampledLaw η d v Q ζ (Icc 0 T) 0 (T + T) ν
  have hSeq : S = sampledLaw η d v Q ζ (Icc 0 T) 0 (T + T) ν' :=
    sampledLawCongrKernel η d v l _ Q ζ (Icc 0 T) 0 (T + T) ν ν' inferInstance hν'm
      (by filter_upwards [hν, hν'] with p hp hp'; exact hp.trans hp'.symm)
  let : IsProbabilityMeasure S := by rw [hSeq]; exact hS'
  have hloc' : S {p | ∃ r ∈ Icc 0 (T + T), D < ‖p.2 r‖} ≤ ENNReal.ofReal (1 / 2) :=
    by rw [hSeq]; exact hloc
  let ambient : MeasurableSpace (Height × Ω) := inferInstance
  let A := MeasurableSpace.comap H inferInstance
  let _ : MeasurableSpace (Height × Ω) := ambient
  have hνA : endpointSigma ν ≤ A := by
    change MeasurableSpace.comap (fun p => ν₀ (H p)) inferInstance ≤ A
    rw [← Function.comp_def, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono ν₀.measurable.comap_le
  have hind : Indep (endpointSigma ν ⊔ noiseSigma ζ (timeSlab 0 1)ᶜ)
      (noiseSigma ζ (timeSlab 0 1)) Q := by
    apply indep_of_indep_of_le_left _ (sup_le_sup_right hνA _)
    apply StationaryRemovalProof.indep_join_left measurable_fst.comap_le
      (Regional.noiseSigma_le hζ.toIsWhiteNoise) (Regional.noiseSigma_le hζ.toIsWhiteNoise)
      (indep_exterior hζ.toIsWhiteNoise _)
    exact indep_of_indep_of_le_right (StationaryProof.product_indep hξ μ univ)
      (sup_le (Regional.noiseSigma_mono (subset_univ _)) (Regional.noiseSigma_mono (subset_univ _)))
  have hmass := mass_from_flow η hw.d_pos hw.v_pos.le hdl hlt hζ hT₀ H hper ν hν
  let L := fun p => Real.log (mass η d v ζ (Icc 0 T) 0 (T + T) ν p).toReal
  have hL : L =ᵐ[Q] fun p => V p - smoothedHeight (T + T) p.1 0 := by
    filter_upwards [hmass] with p hp
    change Real.log (mass η d v ζ (Icc 0 T) 0 (T + T) ν p).toReal = _
    rw [hp, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]
    rfl
  have hmassfin : ∀ᵐ p ∂Q, 0 < mass η d v ζ (Icc 0 T) 0 (T + T) ν p ∧
      mass η d v ζ (Icc 0 T) 0 (T + T) ν p < ⊤ := by
    filter_upwards [hmass] with p hp
    rw [hp]
    exact ⟨ENNReal.ofReal_pos.mpr (Real.exp_pos _), ENNReal.ofReal_lt_top⟩
  have hK : IsRandomFinsetIn Q
      (endpointSigma ν ⊔ noiseSigma ζ (timeSlab (0 + 1 / 4) (0 + 3 / 4))ᶜ) (fun _ => B) := by
    intro F
    exact ⟨{_p : Height × Ω | B = F}, MeasurableSet.const _, EventuallyEq.rfl⟩
  have hL₂ : MemLp L 2 Q := (memLp_congr_ae hL).mpr hVdiff
  obtain ⟨f, hf, _, htest⟩ := htest l hl _ Q ζ hζ d v hw 0
  have hout := htest (Icc 0 T) 0 (T + T) ν inferInstance (active_interval T) hS
    (Icc_subset_Icc le_rfl (by simpa only [zero_add] using hT))
    (Icc_subset_Icc le_rfl (by linarith only [hT])) (by simpa only [zero_add] using hind)
    hmassfin hL₂ B.card B.card (fun _ => B) hK
    (fun _ => Finset.card_image_le) (fun _ => Finset.card_image_le)
    (fun _ i hi i' hi' hne => hsep hlD i hi i' hi' hne)
  let M : Set ((Height × Ω) × Path) := {p | ∃ i ∈ B,
    ‖(4 : ℝ)⁻¹ • ((3 : ℝ) • p.2 (1 / 4) + p.2 (3 / 4)) - latticePoint i.1‖ ≤ 1 ∧
    ‖(2 : ℝ) • (p.2 (3 / 4) - p.2 (1 / 4)) - latticePoint i.2‖ ≤ 1}
  have hM : MeasurableSet M := match_measurable B
  have hbad : S Mᶜ ≤ ENNReal.ofReal (1 / 2) := by
    refine (measure_mono ?_).trans hloc'
    intro p hp
    by_contra h
    change ¬ (∃ r ∈ Icc 0 (T + T), D < ‖p.2 r‖) at h
    push Not at h
    exact hp (hmatch _ _ (h _ ⟨by norm_num, by linarith only [hT]⟩)
      (h _ ⟨by norm_num, by linarith only [hT]⟩))
  have hMlow : (1 / 2 : ℝ) ≤ S.real M := by
    have hc' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbad
    rw [ENNReal.toReal_ofReal (by norm_num)] at hc'
    change S.real Mᶜ ≤ 1 / 2 at hc'
    rw [measureReal_compl hM, probReal_univ] at hc'
    linarith only [hc']
  let m := endpointSigma ν ⊔ noiseSigma ζ (timeSlab (0 + 1 / 4) (0 + 3 / 4))ᶜ
  let _ : MeasurableSpace (Height × Ω) := ambient
  have hm : m ≤ ambient :=
    sup_le ν.measurable.comap_le (Regional.noiseSigma_le hζ.toIsWhiteNoise)
  let Y : Height × Ω → ℝ := fun p => ∑ i ∈ B, (f i p - ∫ p', f i p' ∂Q)
  have hY₀ : ∫ p, Y p ∂Q = 0 := by
    rw [← integral_condExp hm, integral_congr_ae hout.2.2.2.1, Pi.zero_def, integral_zero]
  have hY₂ : (∫ p, Y p ^ 2 ∂Q) ≤ C * B.card * (B.card : ℝ) ^ 2 := by
    rw [← integral_condExp hm]
    exact (integral_mono_ae integrable_condExp (integrable_const _) hout.2.2.2.2.1).trans_eq
      (by simp)
  have hf' (i) : Measurable[(inferInstance : MeasurableSpace Ω).comap Prod.snd] (f i) := by
    have h := hf i
    change Measurable[noiseSigma ζ (timeSlab (0 + 1 / 4) (0 + 3 / 4))] (f i) at h
    rw [StationaryRemovalProof.noiseSigma_pullback ξ Prod.snd] at h
    exact h.mono (MeasurableSpace.comap_mono (Regional.noiseSigma_le hξ.toIsWhiteNoise)) le_rfl
  let X : Ω → ℝ := fun ω => Y (0, ω)
  have hYX : Y = X ∘ Prod.snd := by
    funext p
    exact Finset.sum_congr rfl fun i _ =>
      congrArg (· - ∫ p', f i p' ∂Q) ((hf' i).factorsThrough (show p.2 = p.2 from rfl))
  have hYmeas : Measurable Y := by
    apply Finset.measurable_sum
    intro i _
    exact ((hf' i).mono measurable_snd.comap_le le_rfl).sub_const _
  have hXmeas : Measurable X := hYmeas.comp measurable_prodMk_left
  have hsnd : MeasurePreserving (Prod.snd : Height × Ω → Ω) Q P := measurePreserving_snd
  have hX₂ : MemLp X 2 P := by
    rw [← hsnd.map_eq, memLp_map_measure_iff hXmeas.aestronglyMeasurable hsnd.measurable.aemeasurable]
    rw [← hYX]
    exact (memLp_two_iff_integrable_sq hYmeas.aestronglyMeasurable).2 hout.2.1
  have hXzero : ∫ ω, X ω ∂P = 0 := by
    calc
      _ = ∫ ω, X ω ∂Q.map Prod.snd := by rw [hsnd.map_eq]
      _ = ∫ p, Y p ∂Q := by
        rw [integral_map hsnd.measurable.aemeasurable hXmeas.aestronglyMeasurable, hYX]
        rfl
      _ = 0 := hY₀
  have hXbound : (∫ ω, X ω ^ 2 ∂P) ≤ b := by
    calc
      _ = ∫ ω, X ω ^ 2 ∂Q.map Prod.snd := by rw [hsnd.map_eq]
      _ = ∫ p, Y p ^ 2 ∂Q := by
        rw [integral_map hsnd.measurable.aemeasurable (hXmeas.pow_const 2).aestronglyMeasurable, hYX]
        rfl
      _ ≤ b := hY₂.trans (le_add_of_nonneg_left zero_le_one)
  have hXY : Integrable (fun p => X p.2 * L p) Q := by
    change Integrable (fun p => (X ∘ Prod.snd) p * L p) Q
    rw [← hYX]
    exact hout.2.2.1
  have hsig : q ≤ ∫ p, X p.2 * L p ∂Q := by
    have hsig' : c * (S.real M) ^ 4 ≤ ∫ p, Y p * L p ∂Q := by
      simpa only [zero_add] using hout.2.2.2.2.2
    rw [hYX] at hsig'
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hMlow 4) hc.le).trans hsig'
  have hVm : Measurable V :=
    (maximiserMeasurable.1.comp ((measurable_const.prodMk
      (StationaryProof.measurable_flow hw.d_pos hw.v_pos.le hdl hξ hT₀.le)).prodMk measurable_const))
  have hve (h : Height) : cov[fun ω => V (h, ω), fun ω => V (h, ω); P] =
      Var[fun ω => V (h, ω); P] :=
    covariance_self (hVm.comp measurable_prodMk_left).aemeasurable
  have hvar : Integrable (fun h => Var[fun ω => V (h, ω); P]) μ :=
    hcov.congr (Eventually.of_forall hve)
  rw [stationaryMeanCovariance]
  change q ^ 2 / b ≤ ∫ h, cov[fun ω => V (h, ω), fun ω => V (h, ω); P] ∂μ
  simp_rw [hve]
  exact variance_of_test (F := fun h : Height => smoothedHeight (T + T) h 0)
    hVm hV₂ hX₂ hXzero hXbound hb hq hvar hL hXY hsig

end KPZ.BoundedRadiiProof
