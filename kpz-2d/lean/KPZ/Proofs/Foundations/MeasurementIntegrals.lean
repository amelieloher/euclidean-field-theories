module

import KPZ.Proofs.Common.ObservationTime
import KPZ.Proofs.Common.Covariance
public import KPZ.Statements.Foundations.MeasurementIntegrals
import KPZ.Proofs.Foundations.MeasurementIntegrals.Moments
import KPZ.Proofs.Foundations.Flow.Weak.TimeMeasurable
import KPZ.Proofs.Foundations.Flow.Stationary.Tools
import KPZ.Proofs.Foundations.Flow.Stationary.Transport
import KPZ.Proofs.Foundations.Flow.Basic.Reconstruction
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Measurable
import KPZ.Proofs.Foundations.Flow.Value.MomentEstimates
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean
import KPZ.Proofs.Foundations.Flow.Tools
import KPZ.Proofs.Foundations.Maps.Torus
import KPZ.Proofs.Sec10.MeasurementReduction.ObservationTimeLaw
import KPZ.Proofs.Common.Moments

/-!
Stationary measurement integrals from Section 6.5, Step 1 of the proof of Lemma 6.10,
the proof of Lemma 6.12 and Step 1 of the proof of Proposition 7.5.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Foundations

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

private theorem covariance_integrals {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace l → Ω → ℝ} {μ : Measure Height}
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) (hμ : IsStationaryLaw η d v l μ)
    {b T : ℝ} (hb : 0 < b) (hT : 0 ≤ T) :
    let H (t : ℝ) (z : Height × Ω) := flow η d v ξ 0 t z.1 z.2
    let κ (t : ℝ) (y : Plane) := stationaryMeanCovariance η d v μ P ξ t b 0 y
    Measurable (fun z : Icc (0 : ℝ) T × Plane => κ z.1 z.2) ∧
    Integrable (fun t => κ t 0) (scaledObservationTimeLaw T) ∧
    Integrable (Function.uncurry κ) ((scaledObservationTimeLaw T).prod (volume.restrict (cell l))) ∧
    ∀ t ∈ Icc (0 : ℝ) T, ∀ y : Plane,
      let diff (x : Plane) (z : Height × (Ω × Ω)) :=
        smoothedHeight b (H t (z.1, z.2.1)) x - smoothedHeight b (H t (z.1, z.2.2)) x
      Integrable (fun z => diff 0 z * diff y z) (μ.prod (P.prod P)) ∧
      2 * κ t y = ∫ z, diff 0 z * diff y z ∂μ.prod (P.prod P) := by
  intro H κ
  let : IsProbabilityMeasure μ := hμ.1
  have hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  let : IsProbabilityMeasure (scaledObservationTimeLaw T) :=
    KPZ.scaledObservationTimeLaw_probability T
  let ρ := volume.restrict (cell l)
  have hvol : volume (cell l) = l ^ 2 := by
    conv_lhs => rw [← ENNReal.ofReal_toReal hlt.ne]
    rw [Tools.volume_cell (ENNReal.toReal_pos hl.ne' hlt.ne), ENNReal.ofReal_toReal hlt.ne]
  let : IsFiniteMeasure ρ := ⟨by
    rw [show ρ = volume.restrict (cell l) from rfl, Measure.restrict_apply_univ, hvol]
    exact ENNReal.pow_lt_top hlt⟩
  have hκ : Measurable (fun z : ℝ × Plane => κ (max z.1 0) z.2) :=
    measurable_mean_covariance (η := η) (μ := μ) hd hv hdl hξ b
  obtain ⟨C, hC, hpt⟩ := MeasurementProof.point_moments (η := η)
    hd hv hdl hlt hξ hμ hb hT
  have hcopy (t : ℝ) (ht : t ∈ Icc 0 T) (y : Plane) :=
    copy_covariance (hpt t ht 0).1 (hpt t ht y).1 hC (hpt t ht 0).2 (hpt t ht y).2
  have hmeas : Measurable (fun z : Icc (0 : ℝ) T × Plane => κ z.1 z.2) := by
    have h := hκ.comp ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd :
      Measurable (fun z : Icc (0 : ℝ) T × Plane => ((z.1 : ℝ), z.2)))
    convert h using 1
    ext z
    exact (congrArg (fun t => κ t z.2) (max_eq_left z.1.2.1)).symm
  have hs := KPZ.scaledObservationTimeLaw_ae_mem hT
  have hsprod : ∀ᵐ z ∂(scaledObservationTimeLaw T).prod ρ, z.1 ∈ Icc 0 T :=
    Measure.ae_prod_iff_ae_ae (measurableSet_Icc.preimage measurable_fst) |>.2
      (hs.mono fun _ ht => ae_of_all _ fun _ => ht)
  refine ⟨hmeas, ?_, ?_, fun t ht y => ⟨(hcopy t ht y).1, (hcopy t ht y).2.1⟩⟩
  · have h : Measurable (fun t => κ (max t 0) 0) :=
      hκ.comp (f := fun t : ℝ => (t, (0 : Plane)))
        (measurable_id.prodMk measurable_const)
    have hi : Integrable (fun t => κ (max t 0) 0) (scaledObservationTimeLaw T) := by
      apply (integrable_const ((C + C) ^ 2).toReal).mono' h.aestronglyMeasurable
      filter_upwards [hs] with t ht
      rw [max_eq_left ht.1]
      exact (hcopy t ht 0).2.2
    exact hi.congr (hs.mono fun t ht => congrArg (fun r => κ r 0) (max_eq_left ht.1))
  · have hi : Integrable (fun z : ℝ × Plane => κ (max z.1 0) z.2)
        ((scaledObservationTimeLaw T).prod ρ) := by
      apply (integrable_const ((C + C) ^ 2).toReal).mono' hκ.aestronglyMeasurable
      filter_upwards [hsprod] with z hz
      rw [max_eq_left hz.1]
      exact (hcopy z.1 hz z.2).2.2
    exact hi.congr (hsprod.mono fun z hz => by
      change κ (max z.1 0) z.2 = κ z.1 z.2
      rw [max_eq_left hz.1])

private theorem energy_integrals {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace l → Ω → ℝ} {μ : Measure Height}
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) (hμ : IsStationaryLaw η d v l μ)
    {τ : ℝ} (hτ : 0 < τ) {V V' : Height → ℝ} (hV : Measurable V) (hV' : Measurable V')
    (hbound : ∃ M : ℝ, ∀ h : Height, IsPeriodic l h → |V h| ≤ M ∧ |V' h| ≤ M)
    (hinv : ∀ h : Height, IsPeriodic l h → ∀ c : ℝ,
      V (h + ContinuousMap.const Plane c) = V h) :
    let H (t : ℝ) (z : Height × Ω) := flow η d v ξ 0 t z.1 z.2
    Integrable (fun z : ℝ × (Height × Ω) => V' z.2.1 * (V z.2.1 - V (H z.1 z.2)))
      ((scaledObservationTimeLaw τ).prod (μ.prod P)) ∧
    energyPairing η d v τ μ P ξ V V =
      ∫ z : ℝ × (Height × Ω), (V (H z.1 z.2) - V z.2.1) ^ 2
        ∂(scaledObservationTimeLaw τ).prod (μ.prod P) := by
  intro H
  let : IsProbabilityMeasure μ := hμ.1
  have hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  have hFlow := measurable_window_flow (η := η) hd hv hdl hξ
  obtain ⟨M, hM⟩ := hbound
  let ν := scaledObservationTimeLaw τ
  let : IsProbabilityMeasure ν := KPZ.scaledObservationTimeLaw_probability τ
  have ht : ∀ᵐ t ∂ν, t ∈ Icc 0 τ := KPZ.scaledObservationTimeLaw_ae_mem hτ.le
  have hinit : ∀ᵐ z ∂μ.prod P, IsPeriodic l z.1 :=
    measurePreserving_fst.quasiMeasurePreserving.ae (hμ.2.1.mono fun _ h => h.1)
  have hcenter (t : ℝ) (ht : 0 < t) :
      (μ.prod P).map (fun z => center l (H t z)) = μ :=
    hμ.2.2 _ (μ.prod P) _ (StationaryProof.product_noise hξ μ) Prod.fst measurable_fst
      measurePreserving_fst.map_eq (StationaryProof.product_indep hξ μ _) t ht
  have hperiod (t : ℝ) (ht : 0 ≤ t) : ∀ᵐ z ∂μ.prod P, IsPeriodic l (H t z) := by
    rcases ht.eq_or_lt with he | hp
    · subst t
      exact hinit.mono fun z hz => by simpa [H, FlowProof.flow_diagonal] using hz
    · exact StationaryProof.flow_periodic_of_center_law hl hlt hμ
        (StationaryProof.measurable_flow (η := η) hd hv hdl hξ ht) (hcenter t hp)
  let W (z : ℝ × (Height × Ω)) := V (H (max z.1 0) z.2)
  let U (z : ℝ × (Height × Ω)) := V z.2.1
  let U' (z : ℝ × (Height × Ω)) := V' z.2.1
  have hW : Measurable W := hV.comp hFlow
  have hU : Measurable U := hV.comp measurable_snd.fst
  have hU' : Measurable U' := hV'.comp measurable_snd.fst
  have hper : ∀ᵐ z ∂ν.prod (μ.prod P), z.1 ∈ Icc 0 τ ∧
      IsPeriodic l z.2.1 ∧ IsPeriodic l (H (max z.1 0) z.2) := by
    apply (Measure.ae_prod_iff_ae_ae ?_).2
    · filter_upwards [ht] with t htime
      filter_upwards [hinit, hperiod t htime.1] with z hz hf
      exact ⟨htime, hz, by simpa [max_eq_left htime.1] using hf⟩
    · have hm := (heightBasics l hl hlt).2.2.2.1
      exact (measurableSet_Icc.preimage measurable_fst).inter
        ((hm.preimage measurable_snd.fst).inter (hm.preimage hFlow))
  have hprod (F : ℝ × (Height × Ω) → ℝ) (hF : Measurable F) {K : ℝ}
      (hK : ∀ z, IsPeriodic l z.2.1 → IsPeriodic l (H (max z.1 0) z.2) → ‖F z‖ ≤ K) :
      Integrable F (ν.prod (μ.prod P)) :=
    (integrable_const K).mono' hF.aestronglyMeasurable
      (hper.mono fun z hz => hK z hz.2.1 hz.2.2)
  have hi : Integrable (fun z => U' z * (U z - W z)) (ν.prod (μ.prod P)) := by
    apply hprod _ (hU'.mul (hU.sub hW)) (K := M * (M + M))
    intro z hz hHz
    rw [Pi.mul_apply, Pi.sub_apply, norm_mul, Real.norm_eq_abs (U' z)]
    exact mul_le_mul (hM _ hz).2
      ((norm_sub_le _ _).trans (add_le_add (hM _ hz).1 (hM _ hHz).1))
      (norm_nonneg _) ((abs_nonneg _).trans (hM _ hz).2)
  have hdg : Integrable (fun z => U z * (U z - W z)) (ν.prod (μ.prod P)) := by
    apply hprod _ (hU.mul (hU.sub hW)) (K := M * (M + M))
    intro z hz hHz
    rw [Pi.mul_apply, Pi.sub_apply, norm_mul, Real.norm_eq_abs (U z)]
    exact mul_le_mul (hM _ hz).1
      ((norm_sub_le _ _).trans (add_le_add (hM _ hz).1 (hM _ hHz).1))
      (norm_nonneg _) ((abs_nonneg _).trans (hM _ hz).1)
  have hUsq : Integrable (fun z => U z ^ 2) (ν.prod (μ.prod P)) := by
    apply hprod _ (hU.pow_const 2) (K := M ^ 2)
    intro z hz _
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hM _ hz).1 _
  have hWsq : Integrable (fun z => W z ^ 2) (ν.prod (μ.prod P)) := by
    apply hprod _ (hW.pow_const 2) (K := M ^ 2)
    intro z _ hz
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hM _ hz).1 _
  have hsame : (∫ z, W z ^ 2 ∂ν.prod (μ.prod P)) = ∫ z, U z ^ 2 ∂ν.prod (μ.prod P) := by
    rw [integral_prod _ hWsq, integral_prod _ hUsq]
    apply integral_congr_ae
    filter_upwards [ht] with t htime
    rcases htime.1.eq_or_lt with hh | hh
    · subst t
      simp [W, U, H, FlowProof.flow_diagonal]
    · have hm : Measurable (fun z : Height × Ω => center l (H t z)) :=
        (StationaryProof.measurable_center hl hlt).comp
          (StationaryProof.measurable_flow (η := η) hd hv hdl hξ hh.le)
      calc
        _ = ∫ z : Height × Ω, V (center l (H t z)) ^ 2 ∂μ.prod P := by
          apply integral_congr_ae
          filter_upwards [hperiod t hh.le] with z hz
          have he : center l (H t z) =
              H t z + ContinuousMap.const Plane (-cellMean l (H t z)) := by
            ext x
            rfl
          simp only [W, max_eq_left hh.le, he, hinv _ hz]
        _ = ∫ h, V h ^ 2 ∂μ := by
          rw [← integral_map hm.aemeasurable (hV.pow_const 2).aestronglyMeasurable, hcenter t hh]
        _ = _ := by
          have hm := integral_map (μ := μ.prod P) (φ := Prod.fst)
            measurable_fst.aemeasurable (f := fun h => V h ^ 2)
            (hV.pow_const 2).aestronglyMeasurable
          rw [measurePreserving_fst.map_eq] at hm
          exact hm
  have heq : energyPairing η d v τ μ P ξ V V =
      2 * ∫ z, U z * (U z - W z) ∂ν.prod (μ.prod P) := by
    rw [energyPairing, integral_prod _ hdg]
    congr 1
    apply integral_congr_ae
    filter_upwards [ht, hdg.prod_right_ae] with t htime hi'
    rw [integral_prod _ hi']
    simp only [U, W, H, max_eq_left htime.1]
  have hresult : energyPairing η d v τ μ P ξ V V =
      ∫ z, (W z - U z) ^ 2 ∂ν.prod (μ.prod P) := by
    rw [heq]
    calc
      _ = ∫ z, 2 * (U z * (U z - W z)) ∂ν.prod (μ.prod P) :=
        (integral_const_mul _ _).symm
      _ = ∫ z, (W z - U z) ^ 2 ∂ν.prod (μ.prod P) := by
        have he : (fun z => (W z - U z) ^ 2) =
            (fun z => 2 * (U z * (U z - W z))) + ((fun z => W z ^ 2) - (fun z => U z ^ 2)) := by
          ext z
          simp only [Pi.add_apply, Pi.sub_apply]
          ring
        rw [he, integral_add' (hdg.const_mul 2) (hWsq.sub hUsq), integral_sub' hWsq hUsq,
          hsame, sub_self, add_zero]
  exact ⟨hi.congr (hper.mono fun z hz => by simp [U, U', W, max_eq_left hz.1.1]),
    hresult.trans (integral_congr_ae (hper.mono fun z hz => by
      simp [U, W, max_eq_left hz.1.1]))⟩

public theorem stationaryMeasurementIntegrals : StationaryMeasurementIntegrals.Stmt := by
  intro η Ω mΩ P hP l ξ hξ hl₁ hlt d hd v hv μ hμ
  let : IsProbabilityMeasure μ := hμ.1
  have hl : 0 < l := zero_lt_one.trans_le hl₁
  have hdl : ENNReal.ofReal d ≤ l :=
    ((ENNReal.ofReal_le_ofReal hd.2).trans_eq ENNReal.ofReal_one).trans hl₁
  let H (t : ℝ) (z : Height × Ω) := flow η d v ξ 0 t z.1 z.2
  refine ⟨?_, ?_, ?_⟩
  · intro t ht b hb
    obtain ⟨C, hC, hpt⟩ := MeasurementProof.point_moments (η := η)
      hd.1 hv.le hdl hlt hξ hμ hb ht
    have hm := (measurable_window_height (η := η) hd.1 hv.le hdl hξ b).comp (show Measurable
        (fun z : (Height × Ω) × Plane => ((t, z.2), z.1)) from
      (measurable_const.prodMk measurable_snd).prodMk measurable_fst)
    change Measurable (fun z : (Height × Ω) × Plane =>
      smoothedHeight b (H (max t 0) z.1) z.2) at hm
    rw [max_eq_left ht] at hm
    exact ⟨fun y => (hpt t ⟨ht, le_rfl⟩ y).1,
      MeasurementProof.cell_average_memLp hl hlt hm hC (hpt t ⟨ht, le_rfl⟩)⟩
  · intro b T hb hT
    exact covariance_integrals hd.1 hv.le hdl hlt hξ hμ hb hT
  · intro τ hτ V V' hV hV' hbound hinv
    exact energy_integrals hd.1 hv.le hdl hlt hξ hμ hτ.1 hV hV' hbound hinv

end KPZ.Foundations
