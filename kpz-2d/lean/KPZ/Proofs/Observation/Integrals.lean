module

public import KPZ.Defs.Observation.Measurements
public import KPZ.Statements.Sec10.MeasurementReduction
public import KPZ.Statements.Foundations.MeasurementIntegrals
import KPZ.Proofs.Observation.Law
import KPZ.Proofs.Common.Covariance
import KPZ.Proofs.Common.Moments
import KPZ.Proofs.Foundations.MeasurementIntegrals
import KPZ.Proofs.Foundations.MeasurementIntegrals.Moments
import KPZ.Proofs.Foundations.Flow.Weak.TimeMeasurable
import KPZ.Proofs.Foundations.Flow.Stationary.Tools
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Measurable
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean
import KPZ.Proofs.Foundations.Flow.Tools
import KPZ.Proofs.Foundations.Maps.Torus
import KPZ.Proofs.Sec10.MeasurementReduction.StationaryCellVariance

/-!
# Integrability of the measurements at a general law of observation times

The covariance integrals of `KPZ.Foundations.stationaryMeasurementIntegrals` and the readouts
`KPZ.MeasurementExpansion.variance_integrals` (Steps 1 and 2 of the proof of Proposition 6.11 of
the original paper), copied with β replaced by a law ν of observation times in (0, 1]. They use only that ν
is a probability measure carried by [0, 1].
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Observation.Integrals

open Foundations

private theorem square_integral_bound {E : Type*} [MeasurableSpace E]
    {ν : Measure E} {f : E → ℝ} (hf : MemLp f 2 ν)
    {C : ℝ≥0∞} (hC : C < ⊤) (h : eLpNorm f 2 ν ≤ C) :
    (∫ x, f x ^ 2 ∂ν) ≤ (C ^ 2).toReal := by
  have he := KPZ.lintegral_norm_pow_eq_eLpNorm (p := 2) hf.aestronglyMeasurable (by decide)
  simp_rw [Real.norm_eq_abs, sq_abs] at he
  rw [← ofReal_integral_eq_lintegral_ofReal hf.integrable_sq
    (ae_of_all _ fun _ => sq_nonneg _)] at he
  rw [← ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _), he]
  exact ENNReal.toReal_mono (ENNReal.pow_ne_top hC.ne) (pow_le_pow_left' h 2)

private theorem copy_covariance {E Ω : Type} [MeasurableSpace E] [MeasurableSpace Ω]
    {μ : Measure E} {P : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure P]
    {f g : E × Ω → ℝ} (hf : MemLp f 2 (μ.prod P)) (hg : MemLp g 2 (μ.prod P))
    {C : ℝ≥0∞} (hC : C < ⊤) (hfC : eLpNorm f 2 (μ.prod P) ≤ C)
    (hgC : eLpNorm g 2 (μ.prod P) ≤ C) :
    let D (a : E × Ω → ℝ) (z : E × (Ω × Ω)) := a (z.1, z.2.1) - a (z.1, z.2.2)
    Integrable (fun z => D f z * D g z) (μ.prod (P.prod P)) ∧
    2 * (∫ h, cov[fun ω => f (h, ω), fun ω => g (h, ω); P] ∂μ) =
      (∫ z, D f z * D g z ∂μ.prod (P.prod P)) ∧
    ‖∫ h, cov[fun ω => f (h, ω), fun ω => g (h, ω); P] ∂μ‖ ≤ ((C + C) ^ 2).toReal := by
  intro D
  have hp₁ := (MeasurePreserving.id μ).prod (measurePreserving_fst (μ := P) (ν := P))
  have hp₂ := (MeasurePreserving.id μ).prod (measurePreserving_snd (μ := P) (ν := P))
  have hd (a : E × Ω → ℝ) (ha : MemLp a 2 (μ.prod P)) :
      MemLp (D a) 2 (μ.prod (P.prod P)) :=
    (ha.comp_measurePreserving hp₁).sub (ha.comp_measurePreserving hp₂)
  have hn (a : E × Ω → ℝ) (ha : MemLp a 2 (μ.prod P)) (haC : eLpNorm a 2 (μ.prod P) ≤ C) :
      eLpNorm (D a) 2 (μ.prod (P.prod P)) ≤ C + C := by
    change eLpNorm ((a ∘ _) - (a ∘ _)) 2 _ ≤ _
    exact (eLpNorm_sub_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans (by
      change eLpNorm (a ∘ Prod.map id Prod.fst) 2 _ +
        eLpNorm (a ∘ Prod.map id Prod.snd) 2 _ ≤ _
      rw [eLpNorm_comp_measurePreserving ha.aestronglyMeasurable hp₁,
        eLpNorm_comp_measurePreserving ha.aestronglyMeasurable hp₂]
      exact add_le_add haC haC)
  have he := (KPZ.frozen_covariance_pair hf hg).2.symm
  have hi := (hd f hf).integrable_mul (hd g hg)
  refine ⟨hi, he, ?_⟩
  have hC' : C + C < ⊤ := ENNReal.add_lt_top.mpr ⟨hC, hC⟩
  have hh : ‖∫ z, D f z * D g z ∂μ.prod (P.prod P)‖ ≤ ((C + C) ^ 2).toReal := by
    calc
      _ ≤ ∫ z, (D f z ^ 2 + D g z ^ 2) / 2 ∂μ.prod (P.prod P) := by
        apply norm_integral_le_of_norm_le
          (((hd f hf).integrable_sq.add (hd g hg).integrable_sq).div_const 2)
        exact ae_of_all _ fun z => by
          simp only [Real.norm_eq_abs, abs_mul, Pi.add_apply]
          nlinarith [sq_nonneg (|D f z| - |D g z|), sq_abs (D f z), sq_abs (D g z)]
      _ ≤ _ := by
        rw [integral_div, integral_add (hd f hf).integrable_sq (hd g hg).integrable_sq]
        linarith only [square_integral_bound (hd f hf) hC' (hn f hf hfC),
          square_integral_bound (hd g hg) hC' (hn g hg hgC)]
  rw [← he, norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hh
  linarith only [hh, norm_nonneg (∫ h, cov[fun ω => f (h, ω), fun ω => g (h, ω); P] ∂μ)]

private theorem measurable_window_flow {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace l → Ω → ℝ}
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hξ : IsRegularWhiteNoise l ξ P) :
    Measurable (fun z : ℝ × (Height × Ω) => flow η d v ξ 0 (max z.1 0) z.2.1 z.2.2) :=
    (flowWeak_measurable_clamped_flow η hd hv hdl hξ.measurable_uncurry 0).comp
      ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd)

private theorem measurable_window_height {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace l → Ω → ℝ}
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hξ : IsRegularWhiteNoise l ξ P) (b : ℝ) :
    Measurable (fun z : (ℝ × Plane) × (Height × Ω) =>
      smoothedHeight b (flow η d v ξ 0 (max z.1.1 0) z.2.1 z.2.2) z.1.2) :=
    maximiserMeasurable.1.comp ((measurable_const.prodMk
      ((measurable_window_flow (η := η) hd hv hdl hξ).comp (measurable_fst.fst.prodMk measurable_snd))).prodMk measurable_fst.snd)

private theorem measurable_mean_covariance {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace l → Ω → ℝ} {μ : Measure Height} [IsProbabilityMeasure μ]
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hξ : IsRegularWhiteNoise l ξ P) (b : ℝ) :
    Measurable (fun z : ℝ × Plane =>
      stationaryMeanCovariance η d v μ P ξ (max z.1 0) b 0 z.2) := by
  let H (t : ℝ) (z : Height × Ω) := flow η d v ξ 0 t z.1 z.2
  have hSmooth := measurable_window_height (η := η) hd hv hdl hξ b
  let F (z : ((ℝ × Plane) × Height) × Ω) :=
    smoothedHeight b (H (max z.1.1.1 0) (z.1.2, z.2)) 0
  let G (z : ((ℝ × Plane) × Height) × Ω) :=
    smoothedHeight b (H (max z.1.1.1 0) (z.1.2, z.2)) z.1.1.2
  have hF : Measurable F := hSmooth.comp
    (f := fun z : ((ℝ × Plane) × Height) × Ω => ((z.1.1.1, 0), (z.1.2, z.2)))
    ((measurable_fst.fst.fst.prodMk measurable_const).prodMk
      (measurable_fst.snd.prodMk measurable_snd))
  have hG : Measurable G := hSmooth.comp
    (f := fun z : ((ℝ × Plane) × Height) × Ω => (z.1.1, (z.1.2, z.2)))
    (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  have hmeanF := hF.stronglyMeasurable.integral_prod_right' (ν := P)
  have hmeanG := hG.stronglyMeasurable.integral_prod_right' (ν := P)
  have hinner := ((hF.sub (hmeanF.measurable.comp (measurable_fst (β := Ω)))).mul
    (hG.sub (hmeanG.measurable.comp measurable_fst))).stronglyMeasurable.integral_prod_right'
      (ν := P)
  have hout := (hinner.integral_prod_right' (ν := μ)).measurable
  simpa only [stationaryMeanCovariance, covariance, F, G, H, Pi.mul_apply, Pi.sub_apply, Function.comp_apply] using hout

/-- The mean covariance κ_t(y) of the smoothed heights is integrable in t against ν and in
(t, y) against ν × (Lebesgue on the cell). -/
public theorem covariance_integrals {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace l → Ω → ℝ} {μ : Measure Height}
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) (hμ : IsStationaryLaw η d v l μ)
    {ν : Measure ℝ} (hν : IsObservationLaw 1 ν) :
    let κ (t : ℝ) (y : Plane) := stationaryMeanCovariance η d v μ P ξ t 1 0 y
    Integrable (fun t => κ t 0) ν ∧
    Integrable (Function.uncurry κ) (ν.prod (volume.restrict (cell l))) := by
  intro κ
  let : IsProbabilityMeasure μ := hμ.1
  have hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  let := hν.isProbabilityMeasure
  let ρ := volume.restrict (cell l)
  have hvol : volume (cell l) = l ^ 2 := by
    conv_lhs => rw [← ENNReal.ofReal_toReal hlt.ne]
    rw [Tools.volume_cell (ENNReal.toReal_pos hl.ne' hlt.ne), ENNReal.ofReal_toReal hlt.ne]
  let : IsFiniteMeasure ρ := ⟨by
    rw [show ρ = volume.restrict (cell l) from rfl, Measure.restrict_apply_univ, hvol]
    exact ENNReal.pow_lt_top hlt⟩
  have hκ : Measurable (fun z : ℝ × Plane => κ (max z.1 0) z.2) :=
    measurable_mean_covariance (η := η) (μ := μ) hd hv hdl hξ 1
  obtain ⟨C, hC, hpt⟩ := MeasurementProof.point_moments (η := η)
    hd hv hdl hlt hξ hμ one_pos zero_le_one
  have hcopy (t : ℝ) (ht : t ∈ Icc 0 1) (y : Plane) :=
    copy_covariance (hpt t ht 0).1 (hpt t ht y).1 hC (hpt t ht 0).2 (hpt t ht y).2
  have hs := hν.ae_mem_Icc
  have hsprod : ∀ᵐ z ∂ν.prod ρ, z.1 ∈ Icc (0 : ℝ) 1 :=
    Measure.ae_prod_iff_ae_ae (measurableSet_Icc.preimage measurable_fst) |>.2
      (hs.mono fun _ ht => ae_of_all _ fun _ => ht)
  refine ⟨?_, ?_⟩
  · have h : Measurable (fun t => κ (max t 0) 0) :=
      hκ.comp (f := fun t : ℝ => (t, (0 : Plane)))
        (measurable_id.prodMk measurable_const)
    have hi : Integrable (fun t => κ (max t 0) 0) ν := by
      apply (integrable_const ((C + C) ^ 2).toReal).mono' h.aestronglyMeasurable
      filter_upwards [hs] with t ht
      rw [max_eq_left ht.1]
      exact (hcopy t ht 0).2.2
    exact hi.congr (hs.mono fun t ht => congrArg (fun r => κ r 0) (max_eq_left ht.1))
  · have hi : Integrable (fun z : ℝ × Plane => κ (max z.1 0) z.2) (ν.prod ρ) := by
      apply (integrable_const ((C + C) ^ 2).toReal).mono' hκ.aestronglyMeasurable
      filter_upwards [hsprod] with z hz
      rw [max_eq_left hz.1]
      exact (hcopy z.1 hz z.2).2.2
    exact hi.congr (hsprod.mono fun z hz => by
      change κ (max z.1 0) z.2 = κ z.1 z.2
      rw [max_eq_left hz.1])


private theorem variance_readout {η : Mollifier} {l : ℝ≥0∞} {d v : ℝ}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace l → Ω → ℝ} {μ : Measure Height} [IsProbabilityMeasure μ]
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hξ : IsRegularWhiteNoise l ξ P) {ν : Measure ℝ} (hν : IsObservationLaw 1 ν)
    {Φ : Height → ℝ} (hΦ : Measurable Φ) :
    let V := fun z : ℝ × Height => condVariance η d v P ξ z.1 Φ z.2
    AEStronglyMeasurable V (ν.prod μ) := by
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
  have hs : ∀ᵐ t ∂ν, t ∈ Icc (0 : ℝ) 1 := hν.ae_mem_Icc
  apply hVar.aestronglyMeasurable.congr
  have hs' : ∀ᵐ z : ℝ × Height ∂ν.prod μ, z.1 ∈ Icc (0 : ℝ) 1 :=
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

/-- The readouts of the variance and noise measurements at ν: moments, integrability and the
formulas V = (∫ κ_t(0) ν(dt))/b_ν and Q = (∫∫_{cell} κ_t(y) dy ν(dt))/c_ν. -/
public theorem variance_integrals {η : Mollifier} {l : ℝ≥0∞} {d v : ℝ}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace l → Ω → ℝ} {μ : Measure Height}
    (hξ : IsRegularWhiteNoise l ξ P) (hl : 1 ≤ l) (hlt : l < ⊤)
    (hd : d ∈ Ioc (0 : ℝ) 1) (hv : 0 < v) (hμ : IsStationaryLaw η d v l μ)
    {ν : Measure ℝ} (hν : IsObservationLaw 1 ν) :
    let Φ := fun h : Height => smoothedHeight 1 h 0
    let Ψ := fun h : Height => cellMean l (smoothedHeight 1 h)
    let κ := fun t y => stationaryMeanCovariance η d v μ P ξ t 1 0 y
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ᵐ h ∂μ,
      MemLp (fun ω => Φ (flow η d v ξ 0 t h ω)) 2 P ∧
      MemLp (fun ω => Ψ (flow η d v ξ 0 t h ω)) 2 P) ∧
    Integrable (fun z : ℝ × Height => condVariance η d v P ξ z.1 Φ z.2)
      (ν.prod μ) ∧
    Integrable (fun z : ℝ × Height => condVariance η d v P ξ z.1 Ψ z.2)
      (ν.prod μ) ∧
    Integrable (fun t => κ t 0) ν ∧
    Integrable (Function.uncurry κ) (ν.prod (volume.restrict (cell l))) ∧
    Observation.pointVariance ν η d v μ P ξ =
      (∫ t, κ t 0 ∂ν) / pointVarianceNormalization ν η d l ∧
    Observation.measuredNoise ν η d v μ P ξ =
      (∫ z, κ z.1 z.2 ∂ν.prod (volume.restrict (cell l))) /
        meanTime ν := by
  intro Φ Ψ κ
  let : IsProbabilityMeasure μ := hμ.1
  let := hν.isProbabilityMeasure
  have hdl : ENNReal.ofReal d ≤ l := (ENNReal.ofReal_le_one.mpr hd.2).trans hl
  have hL : 0 < l.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hl).ne' hlt.ne
  have hs : ∀ᵐ t ∂ν, t ∈ Icc (0 : ℝ) 1 := hν.ae_mem_Icc
  obtain ⟨hmom, _, _⟩ :=
    stationaryMeasurementIntegrals η Ω P l ξ hξ hl hlt d hd v hv μ hμ
  obtain ⟨hi₀, hi₂⟩ := covariance_integrals hd.1 hv.le hdl hlt hξ hμ hν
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
  have hVe : (fun t => ∫ h, V t h ∂μ) =ᵐ[ν] (fun t => κ t 0) :=
    hs.mono fun t ht => (hV t ht).2
  have hWe : (fun t => ∫ h, W t h ∂μ) =ᵐ[ν]
      (fun t => (l.toReal ^ 2)⁻¹ * ∫ z in cell l, κ t z) :=
    hs.mono fun t ht => (hW t ht).2.2.2
  have hVi : Integrable (fun z : ℝ × Height => V z.1 z.2) (ν.prod μ) := by
    apply (integrable_prod_iff (variance_readout hd.1 hv.le hdl hξ hν hΦ)).mpr
    refine ⟨hs.mono (fun t ht => (hV t ht).1), hi₀.congr ?_⟩
    filter_upwards [hVe] with t ht
    change κ t 0 = ∫ h, ‖V t h‖ ∂μ
    exact ht.symm.trans (integral_congr_ae (ae_of_all _ fun h =>
      (Real.norm_of_nonneg (hVnon t h)).symm))
  have hWi : Integrable (fun z : ℝ × Height => W z.1 z.2) (ν.prod μ) := by
    apply (integrable_prod_iff (variance_readout hd.1 hv.le hdl hξ hν hΨ)).mpr
    refine ⟨hs.mono (fun t ht => (hW t ht).2.1), (hi₂.integral_prod_left.const_mul (l.toReal ^ 2)⁻¹).congr ?_⟩
    filter_upwards [hWe] with t ht
    change _ = ∫ h, ‖W t h‖ ∂μ
    exact ht.symm.trans (integral_congr_ae (ae_of_all _ fun h =>
      (Real.norm_of_nonneg (hWnon t h)).symm))
  refine ⟨hmom', hVi, hWi, hi₀, hi₂, ?_, ?_⟩
  · unfold Observation.pointVariance
    rw [integral_congr_ae hVe]
    ring
  · unfold Observation.measuredNoise
    rw [integral_congr_ae hWe, integral_const_mul]
    have he := integral_prod (fun p : ℝ × Plane => κ p.1 p.2) hi₂
    dsimp only at he
    rw [← he]
    field_simp [hL.ne', hν.meanTime_pos.ne']

end KPZ.Observation.Integrals
