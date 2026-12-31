module

public import KPZ.Proofs.Foundations.Flow.Value.Centres
public import KPZ.Proofs.Foundations.Flow.Value.Moment
public import KPZ.Statements.Foundations.Value
public import KPZ.Statements.Foundations.Interpolation
public import KPZ.Statements.Foundations.FlowMass
public import KPZ.Statements.Foundations.Kernel
import KPZ.Proofs.Foundations.Flow.Value.Joint
import KPZ.Proofs.Sec08.MomentKernels.Potential

/-!
# The value along the flow

Apply interpolation to the terminal test plus its integrated source. The
weighted path endpoint is the maximiser times the exponential of the value.
The normalization and the two-time free transfer give the weighted drift
of the proof of Lemma 5.2 in integrated form.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Foundations

variable {l : ℝ≥0∞}
variable {η : Mollifier} {d v : ℝ} {Ω : Type} [MeasurableSpace Ω]
variable {P : Measure Ω} {ξ : NoiseSpace l → Ω → ℝ}

omit [MeasurableSpace Ω] in
private theorem initial_flow_eq (h : Height) (ω : Ω) : flow η d v ξ 0 0 h ω = h := by
  have he : evolve η d v ξ 0 0 h ω = (h : Plane → ℝ) := by
    funext y
    simp [evolve]
  rw [flow, he]
  exact ContinuousMap.ext (congrFun (toHeight_of_continuous h.continuous))

private theorem drift_pair_ratio (hMass : FlowMass.Stmt) (hFlow : FlowBasic.Stmt)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    [IsProbabilityMeasure P] (hξ : IsRegularWhiteNoise l ξ P)
    {h : Height} (hh : IsPeriodic l h) {t S : ℝ} (ht : 0 < t) (htS : t < S) :
    let μ := Value.endpointBridge S h 0
    ∀ᵐ ω ∂P,
      pairAt η d v ξ t μ μ ω / massAt η d v ξ t μ ω ^ 2 =
        pairing η d v l (maximiser (S-t) (flow η d v ξ 0 t h ω) 0)
          (maximiser (S-t) (flow η d v ξ 0 t h ω) 0) := by
  dsimp only
  have hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  have hw : Measurable (torusPotential η d v l) :=
    (moments_continuous_periodized_pairPotential η hd hl).measurable
  filter_upwards [Value.weightedEndpoint (η := η) hMass hd hv hdl hlt hξ ht htS hh 0,
    (hFlow η d v l hd hv hdl hlt Ω P ξ hξ 0 t ht.le).2.2.1] with ω hmap hper
  let := Value.periodicMaximiser_probability (sub_pos.mpr htS) hl hlt (hper h hh).1 0
  let y := valueAlong η d v ξ S t h 0 ω
  let m := maximiser (S-t) (flow η d v ξ 0 t h ω) 0
  let μ := Value.endpointBridge S h 0
  have hW := Value.measurable_valueWeight (η := η) hd hv hl hξ.toIsWhiteNoise t ω
  have hM : massAt η d v ξ t μ ω = Real.exp y := by
    rw [massAt]
    simpa using Value.endpointIntegral hW (fun _ => Real.exp_nonneg _) (Real.exp_nonneg _)
      hmap (f := fun _ => 1) measurable_const
  have hP : pairAt η d v ξ t μ μ ω = (Real.exp y)^2 * pairing η d v l m m := by
    rw [pairAt, pairing]
    simpa only [pow_two] using Value.endpointPair hW (fun _ => Real.exp_nonneg _)
      (Real.exp_nonneg _) (Real.exp_nonneg _) hmap hmap hw
  change pairAt η d v ξ t μ μ ω / massAt η d v ξ t μ ω ^ 2 = pairing η d v l m m
  rw [hM, hP]
  field_simp [Real.exp_ne_zero]

/-- The weighted drift, with a killing, follows from the interpolation identity. -/
public theorem valueDrift_of (h1 : Interpolation.Stmt) (h2 : FlowMass.Stmt)
    (h3 : FlowBasic.Stmt) : ValueDrift.Stmt := by
  classical
  intro η d v l hd hv hdl hlt Ω _ P _ ξ hξ h hh n S T θ hT hTS g b hg hb hBound hPer hMild G hG hGrowth
  let Y (t : ℝ) (ω : Ω) := valueAlong η d v ξ S t h 0 ω
  let H (t : ℝ) (ω : Ω) := flow η d v ξ 0 t h ω
  let m (t : ℝ) (ω : Ω) := maximiser (S-t) (H t ω) 0
  let E (t : ℝ) (ω : Ω) := pairing η d v l (m t ω) (m t ω)
  let K (t : ℝ) (ω : Ω) := Real.exp (-(θ * ∫ r in (0 : ℝ)..t, E r ω))
  let D (t : ℝ) (ω : Ω) := ∫ Z, Value.valueDriftIntegrand η d v l (m t ω) G θ (Y t ω) (g t) (b t) Z
    ∂Measure.pi (fun _ : Fin n => m t ω)
  let A (ω : Ω) := K T ω * G (Y T ω) * ∫ Z, g T Z ∂Measure.pi (fun _ : Fin n => m T ω)
  change Integrable A P ∧ Integrable (fun p : ℝ × Ω => K p.1 p.2 * D p.1 p.2)
      ((volume.restrict (Icc 0 T)).prod P) ∧
    ∫ ω, A ω ∂P = G 0 * ∫ Z, g 0 Z ∂Measure.pi (fun _ : Fin n => maximiser S h 0) +
      ∫ t in (0 : ℝ)..T, ∫ ω, K t ω * D t ω ∂P
  rcases hT.eq_or_lt with hz | hT'
  · subst T
    have hY (ω) : Y 0 ω = 0 := by simp [Y, valueAlong, initial_flow_eq]
    have hm (ω) : m 0 ω = maximiser S h 0 := by simp [m, H, initial_flow_eq]
    simp [A, K, hm, hY, integrable_const]
  have hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  let μ := Value.endpointBridge S h 0
  let := Value.endpointBridge_probability (hT.trans_lt hTS) hl hlt hh 0
  let Λ := Measure.pi fun _ : Fin n => μ
  let M (t : ℝ) (ω : Ω) := massAt η d v ξ t μ ω
  let R (t : ℝ) (ω : Ω) := pairAt η d v ξ t μ μ ω / (M t ω)^2
  let KI (t : ℝ) (ω : Ω) := killing η d v ξ (fun _ : Fin 1 => μ) (fun _ => θ) t ω
  let F := Value.mildPathTest T (g T) b
  let B (t : ℝ) (X : Fin n → Path) := b t (Value.evalPositions t X)
  let Φ := Value.normalizedTest n G
  let DI (t : ℝ) (ω : Ω) := Value.pathDrift η d v ξ μ G θ (F t) (B t) t ω
  let AI (ω : Ω) := KI T ω * Φ (fun _ => M T ω) * testAt η d v ξ T Λ (F T) ω
  have hgT : Measurable (g T) := hg.comp measurable_prodMk_left
  obtain ⟨C,hC⟩ := hBound
  obtain ⟨hF,hB,hFB,hFint⟩ := Value.mildPathTest_admissible hT hgT hb
    (fun t ht X => ⟨(hC T ⟨hT,le_rfl⟩ X).1, (hC t ht X).2⟩)
  obtain ⟨hΦ,hΦGrowth⟩ := Value.normalizedTest_admissible n hG hGrowth
  have hI := h1 η d v l hd hv hdl Ω P ξ hξ.toIsWhiteNoise 1 n (fun _ => μ)
    (fun _ => inferInstance) Λ T hT F B hF hB hFB hFint Φ hΦ hΦGrowth (fun _ => θ)
  have hins (t : ℝ) : Value.sourceInsertion η d v l (F t) (B t) t =
      (fun X => -B t X + (∑ i, ∑ j ∈ Finset.Ioi i, torusPotential η d v l (X i t - X j t)) *
        F t X) := by
    funext X
    rfl
  have hI' : Integrable AI P ∧
      Integrable (fun p : ℝ × Ω => KI p.1 p.2 * DI p.1 p.2) ((volume.restrict (Icc 0 T)).prod P) ∧
      ∫ ω, AI ω ∂P = Φ 1 * ∫ X, F 0 X ∂Λ +
        ∫ t in (0 : ℝ)..T, ∫ ω, KI t ω * DI t ω ∂P := by
    simpa only [Fin.sum_univ_one, AI, KI, Φ, M, DI, Value.pathDrift, hins, Λ] using hI
  have hΦ0 : Φ 1 = G 0 := by simp [Φ, Value.normalizedTest, Value.normalizedOnLog, Value.logMass]
  have hInit : ∫ X, F 0 X ∂Λ = ∫ Z, g 0 Z ∂Measure.pi (fun _ : Fin n => maximiser S h 0) :=
    Value.initial_mild_readout hl hlt hT' hTS hh hgT hb (hPer T ⟨hT, le_rfl⟩).1
      (fun r hr => (hPer r ⟨hr.1.le, hr.2⟩).2) (fun z => (hC T ⟨hT, le_rfl⟩ z).1)
      (fun r hr z => (hC r ⟨hr.1.le, hr.2⟩ z).2)
      (fun z => by simpa only [sub_zero] using hMild 0 ⟨le_rfl, hT⟩ z)
  have hw : Measurable (torusPotential η d v l) :=
    (moments_continuous_periodized_pairPotential η hd hl).measurable
  let τ := (volume : Measure ℝ).restrict (Ioo 0 T)
  have hτ : τ = volume.restrict (Icc 0 T) := restrict_Ioo_eq_restrict_Icc
  have htAE : ∀ᵐ t ∂τ, t ∈ Ioo 0 T := ae_restrict_mem measurableSet_Ioo
  let q (p : ℝ × Ω) : (ℝ × Height) × Ω := ((p.1,h),p.2)
  have hq : Measurable q := (measurable_fst.prodMk measurable_const).prodMk measurable_snd
  let H' (p : ℝ × Ω) := H (max 0 p.1) p.2
  let Y' (p : ℝ × Ω) := Y (max 0 p.1) p.2
  let E' (p : ℝ × Ω) := E (max 0 p.1) p.2
  have hHm : Measurable H' := (measurable_valueFlow (η := η) hd hv hdl hξ.toIsWhiteNoise).comp (f := q) hq
  have hYm : Measurable Y' := (measurable_valueAt (η := η) hd hv hdl hξ.toIsWhiteNoise S 0).comp (f := q) hq
  have hEm : Measurable E' := (measurable_energyAt (η := η) hd hv hdl hξ.toIsWhiteNoise S 0 0).comp (f := q) hq
  have hRm : Measurable (fun p : ℝ × Ω => R p.1 p.2) :=
    (Value.measurable_pairPath μ hd hv hl hξ.toIsWhiteNoise hw).div
      ((Value.measurable_massPath (η := η) (μ := μ) hd hv hl hξ.toIsWhiteNoise).pow_const (2 : ℕ))
  have hRω : ∀ᵐ ω ∂P, ∀ᵐ t ∂τ, R t ω = E' (t,ω) := by
    apply (Measure.ae_ae_comm (p := fun t ω => R t ω = E' (t,ω))
      (measurableSet_eq_fun hRm hEm)).mp
    filter_upwards [htAE] with t ht
    filter_upwards [drift_pair_ratio (η := η) h2 h3 hd hv hdl hlt hξ hh ht.1
      (ht.2.trans hTS)] with ω hω
    simpa only [E', max_eq_right ht.1.le] using hω
  have hKω : ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T, KI t ω = K t ω := by
    filter_upwards [hRω] with ω hω
    intro t ht
    have he : (∫ r in (0 : ℝ)..t, R r ω) = ∫ r in (0 : ℝ)..t, E r ω := by
      rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
        ← restrict_Ioo_eq_restrict_Ioc]
      have hR' : (fun r => R r ω) =ᵐ[volume.restrict (Ioo 0 t)] fun r => E' (r,ω) :=
        ae_mono (Measure.restrict_mono (Ioo_subset_Ioo le_rfl ht.2) le_rfl) hω
      apply integral_congr_ae
      filter_upwards [hR', ae_restrict_mem (μ := volume) (s := Ioo 0 t) measurableSet_Ioo]
        with r h hpos
      simpa only [E', max_eq_right hpos.1.le] using h
    change killing η d v ξ (fun _ : Fin 1 => μ) (fun _ => θ) t ω =
      Real.exp (-(θ * ∫ r in (0 : ℝ)..t, E r ω))
    simp only [killing, Fin.sum_univ_one]
    rw [he]
  have hAI : AI =ᵐ[P] A := by
    filter_upwards [hKω, Value.weightedEndpoint (η := η) h2 hd hv hdl hlt hξ hT' hTS hh 0,
      (h3 η d v l hd hv hdl hlt Ω P ξ hξ 0 T hT).2.2.1] with ω hK' hmap hper
    have hW := Value.measurable_valueWeight (η := η) hd hv hl hξ.toIsWhiteNoise T ω
    let := Value.periodicMaximiser_probability (sub_pos.mpr hTS) hl hlt (hper h hh).1 0
    have hM : M T ω = Real.exp (Y T ω) := by
      change massAt η d v ξ T μ ω = _
      rw [massAt]
      simpa only [one_mul, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, mul_one] using
        Value.endpointIntegral hW (fun _ => Real.exp_nonneg _) (Real.exp_nonneg _)
          hmap (f := fun _ => 1) measurable_const
    have hFT : F T = fun X => g T (Value.evalPositions T X) := by
      funext X
      simp only [F, Value.mildPathTest, intervalIntegral.integral_same, add_zero]
    have hTerm : testAt η d v ξ T Λ (F T) ω = (Real.exp (Y T ω))^n *
        ∫ Z, g T Z ∂Measure.pi (fun _ : Fin n => m T ω) := by
      rw [hFT, Value.testAt_as_weighted_integral hW]
      exact Value.weighted_integral_endpoint (Real.exp_nonneg _) hmap hgT
    change KI T ω * Φ (fun _ => M T ω) * testAt η d v ξ T Λ (F T) ω =
      K T ω * G (Y T ω) * ∫ Z, g T Z ∂Measure.pi (fun _ : Fin n => m T ω)
    rw [hK' T ⟨hT,le_rfl⟩, hM, hTerm]
    have he := (Value.normalizedTest_at_exp n hG (Y T ω)).1
    change Φ (fun _ => Real.exp (Y T ω)) * (Real.exp (Y T ω)) ^ n = _ at he
    rw [← mul_assoc, mul_assoc (K T ω), he]
  have hDIeq : (fun p : ℝ × Ω => DI p.1 p.2) =ᵐ[τ.prod P] (fun p => D p.1 p.2) := by
    let s (p : ℝ × Ω) := S - max 0 p.1
    let D' (p : ℝ × Ω) := ∫ Z, Value.valueDriftIntegrand η d v l (m (max 0 p.1) p.2)
      G θ (Y' p) (g p.1) (b p.1) Z ∂Measure.pi (fun _ : Fin n => m (max 0 p.1) p.2)
    have hsm : Measurable s := measurable_const.sub (measurable_const.max measurable_fst)
    have hgm : Measurable (fun p : (ℝ × Ω) × (Fin n → Plane) => g p.1.1 p.2) :=
      hg.comp (measurable_fst.fst.prodMk measurable_snd)
    have hbm : Measurable (fun p : (ℝ × Ω) × (Fin n → Plane) => b p.1.1 p.2) :=
      hb.comp (measurable_fst.fst.prodMk measurable_snd)
    have hD'body : Measurable (fun p : (ℝ × Ω) × (Fin n → Plane) =>
        Value.valueDriftIntegrand η d v l (maximiser (s p.1) (H' p.1) 0)
          G θ (Y' p.1) (g p.1.1) (b p.1.1) p.2) :=
      Value.measurable_valueDriftIntegrand hsm hHm hYm hEm (fun _ => rfl) hw hG.continuous.measurable
        θ (g := fun p => g p.1) (b := fun p => b p.1) hgm hbm
    have hD'm : Measurable D' :=
      Value.measurable_maximiserIntegral hsm hHm 0 hD'body
    have hDIm : Measurable (fun p : ℝ × Ω => DI p.1 p.2) :=
      Value.measurable_pathDrift μ hd hv hl hξ.toIsWhiteNoise hw hG.continuous.measurable θ hF hB
    have hD' : ∀ᵐ p : ℝ × Ω ∂τ.prod P, DI p.1 p.2 = D' p := by
      apply (Measure.ae_prod_iff_ae_ae (p := fun p : ℝ × Ω => DI p.1 p.2 = D' p)
        (measurableSet_eq_fun hDIm hD'm)).mpr
      filter_upwards [htAE] with t ht
      filter_upwards [Value.weightedEndpoint (η := η) h2 hd hv hdl hlt hξ ht.1 (ht.2.trans hTS) hh 0,
        (h3 η d v l hd hv hdl hlt Ω P ξ hξ 0 t ht.1.le).2.2.1] with ω hmap hper
      have hh' : IsPeriodic l (H t ω) := (hper h hh).1
      have hbB (r : ℝ) (hr : r ∈ Icc t T) (z : Fin n → Plane) :=
        (hC r ⟨ht.1.le.trans hr.1, hr.2⟩ z).2
      have hMatch := Value.pathDrift_substitution hd hv hdl hlt hξ.toIsWhiteNoise ht.1 ht.2 hTS
        hh hh' (Y t ω) hmap hG θ (g := g t) hgT (hg.comp measurable_prodMk_left) hb
        (hPer T ⟨hT, le_rfl⟩).1 (fun r hr => (hPer r ⟨ht.1.le.trans hr.1.le, hr.2⟩).2)
        (fun z => (hC T ⟨hT, le_rfl⟩ z).1) (fun z => (hC t ⟨ht.1.le, ht.2.le⟩ z).1)
        hbB (hMild t ⟨ht.1.le, ht.2.le⟩)
      simpa only [DI, μ, F, B, D', Y', m, max_eq_right ht.1.le] using hMatch
    have htp : ∀ᵐ p : ℝ × Ω ∂τ.prod P, p.1 ∈ Ioo 0 T :=
      Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually htAE
    filter_upwards [hD', htp] with p hp ht
    simpa only [D', Y', D, max_eq_right ht.1.le] using hp
  have hBoth : (fun p : ℝ × Ω => KI p.1 p.2 * DI p.1 p.2) =ᵐ[
      (volume.restrict (Icc 0 T)).prod P] fun p => K p.1 p.2 * D p.1 p.2 := by
    rw [← hτ]
    have htp : ∀ᵐ p : ℝ × Ω ∂τ.prod P, p.1 ∈ Ioo 0 T :=
      Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually htAE
    have hk : ∀ᵐ p : ℝ × Ω ∂τ.prod P, ∀ t ∈ Icc 0 T, KI t p.2 = K t p.2 :=
      Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually hKω
    filter_upwards [hDIeq, htp, hk] with p hd ht hk
    exact congrArg₂ (· * ·) (hk p.1 ⟨ht.1.le, ht.2.le⟩) hd
  refine ⟨hI'.1.congr hAI, hI'.2.1.congr hBoth, ?_⟩
  rw [← integral_congr_ae hAI, hI'.2.2, hΦ0, hInit]
  congr 1
  rw [← hτ] at hBoth
  rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT,
    ← restrict_Ioo_eq_restrict_Ioc]
  exact integral_congr_ae ((Measure.ae_ae_of_ae_prod hBoth).mono fun _ ht => integral_congr_ae ht)

end KPZ.Foundations
