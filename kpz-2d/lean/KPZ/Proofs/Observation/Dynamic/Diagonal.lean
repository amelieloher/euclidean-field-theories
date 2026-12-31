module

public import KPZ.Defs.Observation.Dynamic
public import KPZ.Defs.Observation.Measurements
public import KPZ.Defs.StationaryLaw
import KPZ.Proofs.Observation.Law
import KPZ.Proofs.Observation.Dynamic.Sample
import KPZ.Proofs.Sec07.Measurements.FirstVariation
import KPZ.Proofs.Sec07.Measurements.Test
import KPZ.Proofs.Sec07.Measurements.Diagonal
import KPZ.Proofs.Sec07.Measurements.MomentError
import KPZ.Proofs.Sec07.Covariance.FieldMoments
import KPZ.Proofs.Sec07.Covariance.Estimate
import KPZ.Proofs.Closed.FoundationsStationarySolution
import KPZ.Proofs.Closed.FoundationsStationaryLaw
import KPZ.Proofs.Closed.FoundationsFlowLaw
import KPZ.Proofs.Foundations.LinearField.FourierModes
import KPZ.Proofs.Foundations.Flow.Pullback.Laws
import KPZ.Proofs.Foundations.Flow.Stationary.Transport
import KPZ.Proofs.Foundations.Flow.Stationary.Tools
import KPZ.Proofs.Foundations.Flow.Basic.Reconstruction

/-!
# The diagonal entries at fixed cutoff and small strength, at a general law

Copied from `KPZ/Proofs/Sec07/Measurements/Diagonal.lean` and `.../SmallStrength.lean` (original paper,
law β_τ), with β_τ replaced by a law ν on (0, τ], τ ≤ 1 (Step 1 of the proof of Proposition 7.5).
The integrability in time comes from the boundedness of the pair moments
(`KPZ.Observation.DynamicProof.pairMoment_integrable`), and the linear energy from the per-time
covariance of the linear test (`KPZ.Covariance.unitDirectionalTest_moments`).
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace KPZ.Observation.DynamicProof
open Foundations MatrixEntryProof Measurements

private theorem center_initial {η : Mollifier} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {d v : ℝ} {l : ℝ≥0∞} {ξ : NoiseSpace l → Ω → ℝ} {H : ℝ → Ω → Height}
    (hH : IsStationarySolution η d v ξ P H) :
    (fun ω => center l (H 0 ω)) =ᵐ[P] H 0 := by
  filter_upwards [hH.normalised] with ω hω
  ext x
  change H 0 ω x - cellMean l (H 0 ω) = H 0 ω x
  rw [hω, sub_zero]

private theorem endpoint_expectation {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace l → Ω → ℝ} {H : ℝ → Ω → Height} {μ : Measure Height}
    (hH : IsStationarySolution η d v ξ P H) (hμ : IsStationaryLaw η d v l μ)
    (hξ : IsRegularWhiteNoise l ξ P) (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hlt : l < ⊤) (hmap : P.map (H 0) = μ) {t : ℝ} (ht : 0 ≤ t)
    {G : Height × Height → ℝ} (hG : Measurable G) :
    (∫ z, G (z.1, flow η d v ξ 0 t z.1 z.2) ∂μ.prod P) =
      ∫ ω, G (H 0 ω, H t ω) ∂P := by
  let : IsProbabilityMeasure μ := hμ.1
  let ξ' : NoiseSpace l → Height × Ω → ℝ := fun f z => ξ f z.2
  have hξ' : IsRegularWhiteNoise l ξ' (μ.prod P) := StationaryProof.product_noise hξ μ
  have hper := StationaryProof.start_support ((ENNReal.ofReal_pos.2 hd).trans_le hdl) hlt
    hμ (hH.measurable 0) hmap
  obtain ⟨φ, hm, he⟩ := hH.past 0
  have hInd := Pullback.past_indep hξ (show ∃ φ, Measurable[noiseSigma ξ (Iic 0 ×ˢ univ)] φ ∧
    H 0 =ᵐ[P] φ from ⟨φ, hm, (center_initial hH).symm.trans he⟩)
  have hLaw := flowLaw η d v l hd hv hdl hlt Ω P ξ hξ (Height × Ω) (μ.prod P) ξ' hξ'
    0 0 (H 0) Prod.fst (hH.measurable 0) measurable_fst
    (hmap.trans measurePreserving_fst.map_eq.symm) (hper.mono fun _ h => h.1)
    hInd (StationaryProof.product_indep hξ μ _) 1 (fun _ => t) (fun _ => ht)
  let J (p : Height × (Fin 1 → Height)) := G (p.1, p.2 0)
  have hJ : Measurable J := hG.comp (measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd))
  have hs : Measurable (fun ω => (H 0 ω, fun _ : Fin 1 => flow η d v ξ 0 (0+t) (H 0 ω) ω)) :=
    (hH.measurable 0).prodMk (measurable_pi_iff.mpr fun _ =>
      StationaryProof.measurable_random_flow hd hv hdl hξ (by simpa using ht) (hH.measurable 0))
  have hs' : Measurable (fun z : Height × Ω =>
      (z.1, fun _ : Fin 1 => flow η d v ξ' 0 (0+t) z.1 z)) :=
    measurable_fst.prodMk (measurable_pi_iff.mpr fun _ =>
      StationaryProof.measurable_random_flow hd hv hdl hξ' (by simpa using ht) measurable_fst)
  have hprod (z : Height × Ω) :
      flow η d v ξ' 0 t z.1 z = flow η d v ξ 0 t z.1 z.2 := by
    unfold flow evolve ξ' transitionKernel weight
    rfl
  have hcarry : ∀ᵐ ω ∂P, H t ω = flow η d v ξ 0 t (H 0 ω) ω := by
    rcases ht.eq_or_lt with rfl | ht
    · exact ae_of_all _ fun ω => (FlowProof.flow_diagonal (η := η) (d := d) (v := v) ξ 0 (H 0 ω) ω).symm
    · exact hH.flow 0 t ht
  calc
    _ = ∫ p, J p ∂(μ.prod P).map (fun z => (z.1, fun _ : Fin 1 => flow η d v ξ' 0 (0+t) z.1 z)) := by
      rw [integral_map hs'.aemeasurable hJ.aestronglyMeasurable]
      simp only [J, zero_add, hprod]
    _ = ∫ p, J p ∂P.map (fun ω => (H 0 ω, fun _ : Fin 1 => flow η d v ξ 0 (0+t) (H 0 ω) ω)) := by
      rw [hLaw]
    _ = _ := by
      rw [integral_map hs.aemeasurable hJ.aestronglyMeasurable]
      apply integral_congr_ae
      filter_upwards [hcarry] with ω hω
      simp only [J, zero_add, hω]

public theorem stationary_diagonal {η : Mollifier} {d v τ : ℝ} {l : ℝ≥0∞} {ν : Measure ℝ}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace l → Ω → ℝ} {H : ℝ → Ω → Height} {μ : Measure Height}
    (hH : IsStationarySolution η d v ξ P H) (hμ : IsStationaryLaw η d v l μ)
    (hξ : IsRegularWhiteNoise l ξ P) (hd : d ∈ Ioc (0 : ℝ) 1) (hv : 0 < v)
    (hl : 1 ≤ l) (hlt : l < ⊤) (hν : IsObservationLaw τ ν)
    {V : Height → ℝ} (hV : Measurable V) (hb : ∃ K : ℝ, ∀ h : Height, IsPeriodic l h → |V h| ≤ K) :
    let F (t : ℝ) (ω : Ω) := V (H t ω)
    variance V μ = variance (F 0) P ∧
      Integrable (fun t => ∫ ω, F 0 ω * (F 0 ω - F t ω) ∂P) ν ∧
      energyPairing ν η d v μ P ξ V V =
        2 * ∫ t, ∫ ω, F 0 ω * (F 0 ω - F t ω) ∂P ∂ν := by
  intro F
  have hdl : ENNReal.ofReal d ≤ l :=
    ((ENNReal.ofReal_le_ofReal hd.2).trans_eq ENNReal.ofReal_one).trans hl
  obtain ⟨m, _, hm⟩ := stationaryLaw η d v l hd.1 hv.le hdl hlt
  have hmap : P.map (H 0) = μ :=
    (Measure.map_congr (center_initial hH).symm).trans ((hm _ (hH.law 0)).trans (hm μ hμ).symm)
  refine ⟨?_, ?_⟩
  · rw [← hmap]
    exact variance_map hV.aemeasurable (hH.measurable 0).aemeasurable
  obtain ⟨K₀, hK₀⟩ := hb
  let K := max K₀ 0
  have hK : ∀ h : Height, IsPeriodic l h → |V h| ≤ K := fun h hh => (hK₀ h hh).trans (le_max_left _ _)
  have hK' : 0 ≤ K := le_max_right _ _
  let : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  let : IsProbabilityMeasure μ := hμ.1
  have hν₀ : ∀ᵐ t ∂ν, 0 ≤ t := hν.ae_mem_Icc.mono fun _ ht => ht.1
  let G (q : Height × Height) := V q.1 * (V q.1 - V q.2)
  have hG : Measurable G :=
    (hV.comp measurable_fst).mul ((hV.comp measurable_fst).sub (hV.comp measurable_snd))
  have he (t : ℝ) (ht : 0 ≤ t) : (∫ ω, F 0 ω * (F 0 ω - F t ω) ∂P) =
      (∫ h, V h * V h ∂μ) - pairMoment η d v μ P ξ V V t := by
    have h₁ := pair_integrable hd.1 hv.le hdl hlt hξ hμ ht (hV.mul hV) measurable_const
      (mul_nonneg hK' hK') (fun h hp => by
        rw [Pi.mul_apply, abs_mul]
        exact mul_le_mul (hK h hp) (hK h hp) (abs_nonneg _) hK')
      (W := fun _ => (1 : ℝ)) (fun _ _ => le_of_eq abs_one)
    have h₂ := pair_integrable hd.1 hv.le hdl hlt hξ hμ ht hV hV hK' hK hK
    have hI : Integrable (fun z : Height × Ω => G (z.1, flow η d v ξ 0 t z.1 z.2)) (μ.prod P) :=
      (h₁.sub h₂).congr (ae_of_all _ fun z => by
        simp only [G, Pi.sub_apply, Pi.mul_apply, mul_one, mul_sub])
    rw [← endpoint_expectation hH hμ hξ hd.1 hv.le hdl hlt hmap ht hG,
      ← energy_at hd.1 hv.le hdl hlt hξ hμ hV hV hK' hK' hK hK ht]
    exact integral_prod _ hI
  have hpi := pairMoment_integrable hν₀ hd.1 hv.le hdl hlt hξ hμ hV hV hK' hK hK
  have hae : (fun t => ∫ ω, F 0 ω * (F 0 ω - F t ω) ∂P) =ᵐ[ν]
      fun t => (∫ h, V h * V h ∂μ) - pairMoment η d v μ P ξ V V t :=
    hν₀.mono fun t ht => he t ht
  refine ⟨((integrable_const _).sub hpi).congr hae.symm, ?_⟩
  rw [energy_difference hν₀ hd.1 hv.le hdl hlt hξ hμ hV hV hK' hK' hK hK, integral_congr_ae hae,
    integral_sub (integrable_const _) hpi, integral_const, probReal_univ, one_smul]

private theorem normalized_lp_error {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {F L : Ω → ℝ} (hL : MemLp L 2 P)
    {C v : ℝ} (hC : 0 ≤ C) (hv : 0 < v)
    (he : eLpNorm (fun ω => F ω - Real.sqrt v * L ω) 2 P ≤ ENNReal.ofReal (C * v)) :
    MemLp (fun ω => (Real.sqrt v)⁻¹ * F ω) 2 P ∧
    lpNorm ((fun ω => (Real.sqrt v)⁻¹ * F ω) - L) 2 P ≤ C * Real.sqrt v := by
  let s := Real.sqrt v
  have hs : 0 < s := Real.sqrt_pos.mpr hv
  let E := fun ω => F ω - s * L ω
  have hE : MemLp E 2 P :=
    he.trans_lt ENNReal.ofReal_lt_top
  have hdiff : (fun ω => s⁻¹ * F ω) - L = s⁻¹ • E := by
    funext ω
    change s⁻¹ * F ω - L ω = s⁻¹ * (F ω - s * L ω)
    rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]
  have hsum : (fun ω => s⁻¹ * F ω) = s⁻¹ • E + L := by
    rw [← hdiff, sub_add_cancel]
  refine ⟨hsum ▸ (hE.const_smul s⁻¹).add hL, ?_⟩
  have hE' : lpNorm E 2 P ≤ C * v := by
    rw [← toReal_eLpNorm, ← ENNReal.toReal_ofReal (mul_nonneg hC hv.le)]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top he
  rw [hdiff, lpNorm_const_smul]
  change ‖s⁻¹‖ * lpNorm E 2 P ≤ _
  rw [Real.norm_of_nonneg (inv_nonneg.mpr hs.le)]
  calc
    _ ≤ s⁻¹ * (C * v) := mul_le_mul_of_nonneg_left hE' (inv_nonneg.mpr hs.le)
    _ = _ := by
      change s⁻¹ * (C * v) = C * s
      rw [← Real.sq_sqrt hv.le]
      field_simp [hs.ne']
      change C * s^2 = s^2 * C
      ring

private theorem integral_energy_error {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {U L : ℝ → Ω → ℝ} (hU : ∀ t, MemLp (U t) 2 P) (hL : ∀ t, MemLp (L t) 2 P)
    {B E : ℝ} (hB : 0 ≤ B) (hE : 0 ≤ E)
    (hu : ∀ t, lpNorm (U t - L t) 2 P ≤ E)
    (hl : ∀ t, lpNorm (L t) 2 P ≤ B) (t : ℝ) :
    |(∫ ω, U 0 ω * (U 0 ω - U t ω) ∂P) - ∫ ω, L 0 ω * (L 0 ω - L t ω) ∂P| ≤
      2 * E * (2 * B + E) := by
  have hUb (r : ℝ) : lpNorm (U r) 2 P ≤ B + E :=
    (lpNorm_le_lpNorm_add_lpNorm_sub' (hL r) (by norm_num)).trans (add_le_add (hl r) (hu r))
  have h := product_error (hU 0) ((hU 0).sub (hU t)) (hL 0) ((hL 0).sub (hL t))
  have heq : U 0 - U t - (L 0 - L t) = (U 0 - L 0) - (U t - L t) := by abel
  have h₁ : lpNorm (U 0 - U t) 2 P ≤ 2 * (B + E) :=
    (lpNorm_sub_le (hU 0) (by norm_num)).trans (by linarith only [hUb 0, hUb t])
  have h₂ : lpNorm (U 0 - U t - (L 0 - L t)) 2 P ≤ 2 * E := by
    rw [heq]
    exact (lpNorm_sub_le ((hU 0).sub (hL 0)) (by norm_num)).trans (by linarith only [hu 0, hu t])
  refine h.trans ?_
  calc
    _ ≤ E * (2 * (B + E)) + B * (2 * E) := add_le_add (mul_le_mul (hu 0) h₁ lpNorm_nonneg hE)
      (mul_le_mul (hl 0) h₂ lpNorm_nonneg hB)
    _ = _ := by ring

private theorem scaled_energy_integral {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {s : ℝ} {F : ℝ → Ω → ℝ} :
    (fun t => ∫ ω, (s * F 0 ω) * (s * F 0 ω - s * F t ω) ∂P) =
      fun t => s^2 * ∫ ω, F 0 ω * (F 0 ω - F t ω) ∂P := by
  funext t
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun ω => by ring)

public theorem fixed_strength_diagonal (η : Mollifier) (ψ : MatrixBump)
    {τ : ℝ} {ν : Measure ℝ} (hν : IsObservationLaw τ ν) {d : ℝ} (hd : d ∈ Ioc (0 : ℝ) 1)
    {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤) :
    ∃ M : ℝ, 0 < M ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
    ∀ v ∈ Ioc (0 : ℝ) 1, ∀ μ : Measure Height, IsStationaryLaw η d v l μ →
      let Φ := directionalHeightTest η ψ d l 0
      |energyPairing ν η d v μ P ξ Φ Φ / v - linearDirectionalEnergy ν η ψ d l 1| ≤
        M * Real.sqrt v ∧
      |variance Φ μ / v - directionalCovariance η ψ d l 0| ≤ M * Real.sqrt v := by
  let Φ := directionalHeightTest η ψ d l 0
  have h₀ := zero_lt_one.trans_le hl
  have hdl : ENNReal.ofReal d ≤ l :=
    ((ENNReal.ofReal_le_ofReal hd.2).trans_eq ENNReal.ofReal_one).trans hl
  obtain ⟨hsm, hper, _⟩ := directional_test_data η ψ hd hl hlt
  obtain ⟨hΦ, hΦb, hΦi⟩ := normalized_test_properties h₀ hlt hsm.continuous hper
  obtain ⟨C, hC, herror⟩ := firstVariation η ψ hd hl hlt
  let B := Real.sqrt (directionalCovariance η ψ d l 0)
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  let M := 4 * C * (2 * B + C)
  refine ⟨M, by dsimp only [M]; positivity, ?_⟩
  intro Ω _ P _ ξ hξ v hv μ hμ
  obtain ⟨⟨H, hH⟩, _⟩ := stationarySolution η d v l hd.1 hv.1.le hdl hlt Ω P ξ hξ
  let F (t : ℝ) (ω : Ω) := Φ (H t ω)
  let L := Covariance.unitDirectionalTest η ψ d 1 ξ
  let U (t : ℝ) (ω : Ω) := (Real.sqrt v)⁻¹ * F t ω
  obtain ⟨hL, hLmom⟩ := Covariance.unitDirectionalTest_moments stationaryHeatFourierModes
    η ψ Ω P hξ hl hlt hd one_pos
  have hLn (t : ℝ) : lpNorm (L t) 2 P = B := by
    rw [lpNorm_two_real (hL t).1]
    simp only [pow_two]
    change Real.sqrt (∫ ω, L t ω * L t ω ∂P) = B
    rw [hLmom]
    simp [B]
  have hU (t : ℝ) : MemLp (U t) 2 P ∧ lpNorm (U t - L t) 2 P ≤ C * Real.sqrt v :=
    normalized_lp_error (hL t).1 hC.le hv.1
      (herror Ω P ξ hξ v hv H hH t)
  obtain ⟨hV, hI, hE⟩ := stationary_diagonal hH hμ hξ hd hv.1 hl hlt hν (V := Φ) hΦ hΦb
  let : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  have hLt (t : ℝ) : (∫ ω, L 0 ω * (L 0 ω - L t ω) ∂P) =
      directionalCovariance η ψ d l 0 - directionalCovariance η ψ d l (1 * |t|) := by
    have h₁ : Integrable (fun ω => L 0 ω * L 0 ω) P := (hL 0).1.integrable_mul (hL 0).1
    have h₂ : Integrable (fun ω => L 0 ω * L t ω) P := (hL 0).1.integrable_mul (hL t).1
    simp_rw [mul_sub]
    rw [integral_sub h₁ h₂, hLmom, hLmom]
    simp
  have hCc : ContinuousOn (fun t => directionalCovariance η ψ d l 0 -
      directionalCovariance η ψ d l (1 * |t|)) (Icc 0 τ) :=
    continuousOn_const.sub ((Covariance.covariance_contDiffOn η ψ d hl hlt).continuousOn.comp
      (continuous_const.mul continuous_abs).continuousOn (fun t _ => mul_nonneg zero_le_one
        (abs_nonneg t)))
  have hLI : Integrable (fun t => ∫ ω, L 0 ω * (L 0 ω - L t ω) ∂P) ν := by
    simp_rw [hLt]
    rw [← Measure.restrict_eq_self_of_ae_mem hν.ae_mem_Icc]
    exact hCc.integrableOn_compact isCompact_Icc
  have hLE : 2 * (∫ t, ∫ ω, L 0 ω * (L 0 ω - L t ω) ∂P ∂ν) =
      linearDirectionalEnergy ν η ψ d l 1 := by
    simp_rw [hLt]
    unfold linearDirectionalEnergy
    rw [div_one]
    congr 1
    refine integral_congr_ae (hν.ae_mem_Icc.mono fun t ht => ?_)
    simp only [abs_of_nonneg ht.1]
  have hLV : variance (L 0) P = directionalCovariance η ψ d l 0 := by
    rw [variance_of_integral_eq_zero (hL 0).1.aestronglyMeasurable.aemeasurable (hL 0).2]
    simp_rw [pow_two]
    rw [hLmom]
    simp
  have hs : 0 ≤ Real.sqrt v := Real.sqrt_nonneg v
  have hs₁ : Real.sqrt v ≤ 1 := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hv.2
  have hscale : ((Real.sqrt v)⁻¹)^2 = v⁻¹ := by rw [inv_pow, Real.sq_sqrt hv.1.le]
  have hUI : Integrable (fun t => ∫ ω, U 0 ω * (U 0 ω - U t ω) ∂P) ν := by
    change Integrable (fun t => ∫ ω, ((Real.sqrt v)⁻¹ * F 0 ω) *
      ((Real.sqrt v)⁻¹ * F 0 ω - (Real.sqrt v)⁻¹ * F t ω) ∂P) ν
    rw [scaled_energy_integral (P := P) (F := F)]
    exact hI.const_mul _
  have hUE : energyPairing ν η d v μ P ξ Φ Φ / v =
      2 * ∫ t, ∫ ω, U 0 ω * (U 0 ω - U t ω) ∂P ∂ν := by
    rw [hE]
    change _ = 2 * ∫ t, ∫ ω, ((Real.sqrt v)⁻¹ * F 0 ω) *
      ((Real.sqrt v)⁻¹ * F 0 ω - (Real.sqrt v)⁻¹ * F t ω) ∂P ∂ν
    simp_rw [congrFun (scaled_energy_integral (P := P) (F := F))]
    rw [integral_const_mul, hscale]
    ring
  have hUV : variance Φ μ / v = variance (U 0) P := by
    rw [hV]
    change _ = variance (fun ω => (Real.sqrt v)⁻¹ * F 0 ω) P
    rw [variance_const_mul, hscale, div_eq_mul_inv, mul_comm]
  constructor
  · rw [hUE, ← hLE, ← mul_sub, ← integral_sub hUI hLI, abs_mul, abs_of_nonneg two_pos.le]
    have hb : |∫ t, ((∫ ω, U 0 ω * (U 0 ω - U t ω) ∂P) -
        ∫ ω, L 0 ω * (L 0 ω - L t ω) ∂P) ∂ν| ≤
        2 * (C * Real.sqrt v) * (2 * B + C) := by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le_const (C := 2 * (C * Real.sqrt v) * (2 * B + C)) ?_).trans_eq
        (by simp [Measure.real])
      exact ae_of_all _ fun t => by
        rw [Real.norm_eq_abs]
        refine (integral_energy_error (fun t => (hU t).1) (fun t => (hL t).1) hB
          (mul_nonneg hC.le hs) (fun t => (hU t).2) (fun t => (hLn t).le) t).trans ?_
        gcongr
        exact mul_le_of_le_one_right hC.le hs₁
    dsimp only [M]
    linarith only [hb]
  · rw [hUV, ← hLV]
    have h := variance_error (g := L 0) (hU 0).1 (hL 0).1 (hL 0).2
    have hu := (lpNorm_le_lpNorm_add_lpNorm_sub' (hL 0).1 (by norm_num)).trans
      (add_le_add (hLn 0).le (hU 0).2)
    have hCe := mul_le_of_le_one_right hC.le hs₁
    have herr := (hU 0).2
    refine h.trans ?_
    calc
      _ ≤ C * Real.sqrt v * (B + C + B) + (C * Real.sqrt v) * C := by
        rw [hLn, pow_two]
        exact add_le_add
          (mul_le_mul herr (add_le_add_left (hu.trans (add_le_add_right hCe B)) B)
            (add_nonneg lpNorm_nonneg hB) (mul_nonneg hC.le hs))
          (mul_le_mul herr (herr.trans hCe) lpNorm_nonneg (mul_nonneg hC.le hs))
      _ ≤ M * Real.sqrt v := by
        dsimp only [M]
        nlinarith only [mul_nonneg (mul_nonneg hC.le hs) (show 0 ≤ 6 * B + 2 * C by positivity)]

end KPZ.Observation.DynamicProof
