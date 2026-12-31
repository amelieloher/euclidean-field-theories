module

public import KPZ.Statements.Sec10.MeasurementReduction
import KPZ.Proofs.Foundations.MeasurementIntegrals
import KPZ.Proofs.Foundations.Flow.Weak.TimeMeasurable
import KPZ.Proofs.Foundations.Flow.Stationary.Tools
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Measurable
import KPZ.Proofs.Sec10.MeasurementReduction.StationaryCellVariance
import KPZ.Proofs.Sec10.MeasurementReduction.ObservationTimeLaw

/-! Conditional variances, Fubini, and the two covariance readouts in
Steps 1 and 2 of the proof of Proposition 6.11. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.MeasurementExpansion

open Foundations

private theorem variance_readout {η : Mollifier} {l : ℝ≥0∞} {d v : ℝ}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace l → Ω → ℝ} {μ : Measure Height} [IsProbabilityMeasure μ]
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hξ : IsRegularWhiteNoise l ξ P) {Φ : Height → ℝ} (hΦ : Measurable Φ) :
    let V := fun z : ℝ × Height => condVariance η d v P ξ z.1 Φ z.2
    AEStronglyMeasurable V (observationTimeLaw.prod μ) := by
  intro V
  have hF : Measurable (fun z : (ℝ × Height) × Ω =>
      Φ (flow η d v ξ 0 (max z.1.1 0) z.1.2 z.2)) :=
    hΦ.comp (flowWeak_measurable_clamped_flow η hd hv hdl hξ.measurable_uncurry 0)
  let F (z : (ℝ × Height) × Ω) := Φ (flow η d v ξ 0 (max z.1.1 0) z.1.2 z.2)
  let m (z : ℝ × Height) := ∫ ω, F (z, ω) ∂P
  have hm : Measurable m := (hF.stronglyMeasurable.integral_prod_right' (ν := P)).measurable
  have hVar : Measurable (fun z : ℝ × Height =>
      ∫ ω, (F (z, ω) - m z) ^ 2 ∂P) :=
    (((hF.sub (hm.comp measurable_fst)).pow_const 2).stronglyMeasurable.integral_prod_right'
      (ν := P)).measurable
  have hs : ∀ᵐ t ∂observationTimeLaw, t ∈ Icc (0 : ℝ) 1 :=
    ae_iff.mpr observationTimeLawFacts.2.1
  apply hVar.aestronglyMeasurable.congr
  have hs' : ∀ᵐ z : ℝ × Height ∂observationTimeLaw.prod μ, z.1 ∈ Icc (0 : ℝ) 1 :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.preimage measurable_fst)).mpr
      (hs.mono fun _ ht => ae_of_all _ fun _ => ht)
  filter_upwards [hs'] with z hz
  change _ = variance (fun ω => Φ (flow η d v ξ 0 z.1 z.2 ω)) P
  have he (ω : Ω) : F (z, ω) = Φ (flow η d v ξ 0 z.1 z.2 ω) := by
    dsimp only [F]
    rw [max_eq_left hz.1]
  simp_rw [← he]
  exact (variance_eq_integral (hF.comp (measurable_const.prodMk measurable_id)).aemeasurable).symm

private theorem variance_section {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure Height} [IsProbabilityMeasure μ]
    {F : Height × Ω → ℝ} (hf : Measurable F) (hLp : MemLp F 2 (μ.prod P)) :
    Integrable (fun h => variance (fun ω => F (h, ω)) P) μ := by
  let m (h : Height) := ∫ ω, F (h, ω) ∂P
  have hm : Measurable m := (hf.stronglyMeasurable.integral_prod_right' (ν := P)).measurable
  have hF (h : Height) : Measurable (fun ω => F (h, ω)) :=
    hf.comp (measurable_const.prodMk measurable_id)
  have he (h : Height) : variance (fun ω => F (h, ω)) P = ∫ ω, (F (h, ω) - m h) ^ 2 ∂P :=
    variance_eq_integral (hF h).aemeasurable
  have hV : Measurable (fun h => variance (fun ω => F (h, ω)) P) := by
    simp_rw [he]
    exact (((hf.sub (hm.comp measurable_fst)).pow_const 2).stronglyMeasurable.integral_prod_right'
      (ν := P)).measurable
  exact hLp.integrable_sq.integral_prod_left.mono' hV.aestronglyMeasurable (ae_of_all _ fun h => by
    rw [Real.norm_of_nonneg (variance_nonneg _ _)]
    exact variance_le_expectation_sq (hF h).aestronglyMeasurable)

public theorem variance_integrals {η : Mollifier} {l : ℝ≥0∞} {d v : ℝ}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace l → Ω → ℝ} {μ : Measure Height}
    (hξ : IsRegularWhiteNoise l ξ P) (hl : 1 ≤ l) (hlt : l < ⊤)
    (hd : d ∈ Ioc (0 : ℝ) 1) (hv : 0 < v) (hμ : IsStationaryLaw η d v l μ) :
    let Φ := fun h : Height => smoothedHeight 1 h 0
    let Ψ := fun h : Height => cellMean l (smoothedHeight 1 h)
    let κ := fun t y => stationaryMeanCovariance η d v μ P ξ t 1 0 y
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ᵐ h ∂μ,
      MemLp (fun ω => Φ (flow η d v ξ 0 t h ω)) 2 P ∧
      MemLp (fun ω => Ψ (flow η d v ξ 0 t h ω)) 2 P) ∧
    Integrable (fun z : ℝ × Height => condVariance η d v P ξ z.1 Φ z.2)
      (observationTimeLaw.prod μ) ∧
    Integrable (fun z : ℝ × Height => condVariance η d v P ξ z.1 Ψ z.2)
      (observationTimeLaw.prod μ) ∧
    Integrable (fun t => κ t 0) observationTimeLaw ∧
    Integrable (Function.uncurry κ) (observationTimeLaw.prod (volume.restrict (cell l))) ∧
    pointVariance η d v μ P ξ =
      (∫ t, κ t 0 ∂observationTimeLaw) / pointVarianceNormalization η d l ∧
    measuredNoise η d v μ P ξ =
      (∫ z, κ z.1 z.2 ∂observationTimeLaw.prod (volume.restrict (cell l))) /
        meanObservationTime := by
  intro Φ Ψ κ
  let : IsProbabilityMeasure μ := hμ.1
  let : IsProbabilityMeasure observationTimeLaw := observationTimeLawFacts.1
  have hdl : ENNReal.ofReal d ≤ l := (ENNReal.ofReal_le_one.mpr hd.2).trans hl
  have hL : 0 < l.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hl).ne' hlt.ne
  have hs : ∀ᵐ t ∂observationTimeLaw, t ∈ Icc (0 : ℝ) 1 :=
    ae_iff.mpr observationTimeLawFacts.2.1
  obtain ⟨hmom, hcov, _⟩ :=
    stationaryMeasurementIntegrals η Ω P l ξ hξ hl hlt d hd v hv μ hμ
  have hscaled : scaledObservationTimeLaw 1 = observationTimeLaw := by
    unfold scaledObservationTimeLaw
    simp
  obtain ⟨_, hi₀, hi₂, _⟩ := hcov 1 1 one_pos zero_le_one
  rw [hscaled] at hi₀ hi₂
  have hΦ : Measurable Φ := maximiserMeasurable.1.comp
    ((measurable_const.prodMk measurable_id).prodMk measurable_const)
  have hΨ : Measurable Ψ := by
    have hm : Measurable (fun p : Height × Plane => smoothedHeight 1 p.1 p.2) :=
      maximiserMeasurable.1.comp
        ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
    exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (cell l))).measurable.const_mul _
  have hmflow (t : ℝ) (ht : 0 ≤ t) := StationaryProof.measurable_flow (η := η) hd.1 hv.le hdl hξ ht
  have hsections {F : Height × Ω → ℝ} (hf : Measurable F) (hi : MemLp F 2 (μ.prod P)) :
      ∀ᵐ h ∂μ, MemLp (fun ω => F (h, ω)) 2 P := by
    exact Filter.Eventually.mono (q := fun h => MemLp (fun ω => F (h, ω)) 2 P)
      hi.integrable_sq.prod_right_ae fun h hh =>
        (memLp_two_iff_integrable_sq
          (hf.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mpr hh
  have hmom' (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ∀ᵐ h ∂μ,
      MemLp (fun ω => Φ (flow η d v ξ 0 t h ω)) 2 P ∧
      MemLp (fun ω => Ψ (flow η d v ξ 0 t h ω)) 2 P := by
    obtain ⟨hp, hc⟩ := hmom t ht.1 1 one_pos
    let F (z : Height × Ω) := Φ (flow η d v ξ 0 t z.1 z.2)
    let G (z : Height × Ω) := Ψ (flow η d v ξ 0 t z.1 z.2)
    change ∀ᵐ h ∂μ, MemLp (fun ω => F (h, ω)) 2 P ∧ MemLp (fun ω => G (h, ω)) 2 P
    exact Filter.Eventually.and
      (p := fun h => MemLp (fun ω => F (h, ω)) 2 P)
      (q := fun h => MemLp (fun ω => G (h, ω)) 2 P)
      (hsections (F := F) (hΦ.comp (hmflow t ht.1)) (hp 0))
      (hsections (F := G) (hΨ.comp (hmflow t ht.1)) hc)
  let V (t : ℝ) := condVariance η d v P ξ t Φ
  let W (t : ℝ) := condVariance η d v P ξ t Ψ
  have hVnon (t : ℝ) (h : Height) : 0 ≤ V t h := variance_nonneg _ _
  have hWnon (t : ℝ) (h : Height) : 0 ≤ W t h := variance_nonneg _ _
  have hV (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      Integrable (V t) μ ∧ (∫ h, V t h ∂μ) = κ t 0 := by
    have hf : Measurable (fun p : Height × Ω => Φ (flow η d v ξ 0 t p.1 p.2)) :=
      hΦ.comp (hmflow t ht.1)
    refine ⟨variance_section (F := fun p : Height × Ω => Φ (flow η d v ξ 0 t p.1 p.2))
      hf ((hmom t ht.1 1 one_pos).1 0), ?_⟩
    apply integral_congr_ae
    apply ae_of_all
    intro h
    have hg : Measurable (fun ω => Φ (flow η d v ξ 0 t h ω)) :=
      hf.comp (f := fun ω => (h, ω)) (measurable_const.prodMk measurable_id)
    exact (covariance_self hg.aemeasurable).symm
  have hW (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :=
    stationaryMeanCellVariance η l hlt Ω P ξ hξ d v hd.1 hv.le hdl μ hμ t 1 ht.1 one_pos
  have hVe : (fun t => ∫ h, V t h ∂μ) =ᵐ[observationTimeLaw] (fun t => κ t 0) :=
    hs.mono fun t ht => (hV t ht).2
  have hWe : (fun t => ∫ h, W t h ∂μ) =ᵐ[observationTimeLaw]
      (fun t => (l.toReal ^ 2)⁻¹ * ∫ z in cell l, κ t z) :=
    hs.mono fun t ht => (hW t ht).2.2.2
  have hVi : Integrable (fun z : ℝ × Height => V z.1 z.2) (observationTimeLaw.prod μ) := by
    apply (integrable_prod_iff (variance_readout hd.1 hv.le hdl hξ hΦ)).mpr
    refine ⟨hs.mono (fun t ht => (hV t ht).1), hi₀.congr ?_⟩
    filter_upwards [hVe] with t ht
    change κ t 0 = ∫ h, ‖V t h‖ ∂μ
    exact ht.symm.trans (integral_congr_ae (ae_of_all _ fun h =>
      (Real.norm_of_nonneg (hVnon t h)).symm))
  have hWi : Integrable (fun z : ℝ × Height => W z.1 z.2) (observationTimeLaw.prod μ) := by
    apply (integrable_prod_iff (variance_readout hd.1 hv.le hdl hξ hΨ)).mpr
    refine ⟨hs.mono (fun t ht => (hW t ht).2.1), (hi₂.integral_prod_left.const_mul (l.toReal ^ 2)⁻¹).congr ?_⟩
    filter_upwards [hWe] with t ht
    change _ = ∫ h, ‖W t h‖ ∂μ
    exact ht.symm.trans (integral_congr_ae (ae_of_all _ fun h =>
      (Real.norm_of_nonneg (hWnon t h)).symm))
  refine ⟨hmom', hVi, hWi, hi₀, hi₂, ?_, ?_⟩
  · unfold pointVariance
    rw [integral_congr_ae hVe]
    ring
  · unfold measuredNoise
    rw [integral_congr_ae hWe, integral_const_mul]
    have he := integral_prod (fun p : ℝ × Plane => κ p.1 p.2) hi₂
    dsimp only at he
    rw [← he]
    field_simp [hL.ne', observationTimeLawFacts.2.2.2.2.ne']

end KPZ.MeasurementExpansion
