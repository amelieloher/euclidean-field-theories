module

public import KPZ.Proofs.Sec05.Comparison.Stopped
public import KPZ.Statements.Sec05.Energy
import KPZ.Proofs.Sec05.Energy.Basic
import KPZ.Proofs.Sec05.Energy.Stationary
import KPZ.Proofs.Foundations.Flow.Adapted.JointTime
import KPZ.Proofs.Closed.FoundationsStationaryKernel
import KPZ.Proofs.Closed.FoundationsFlowBasic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# The exceptional energy event

Stationarity and the first energy moment control the probability of the
exceptional energy event.
-/

open Filter MeasureTheory Set
open scoped ENNReal

namespace KPZ.Comparison

variable {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
variable {ξ : NoiseSpace l → Ω → ℝ}

private noncomputable def instantaneousEnergy (ξ : NoiseSpace l → Ω → ℝ)
    (η : Mollifier) (d v s T : ℝ) (p : ℝ × (Height × Ω)) : ℝ :=
  let A := maximiser (s + T - max 0 p.1) (flow η d v ξ 0 (max 0 p.1) p.2.1 p.2.2) 0
  pairing η d v l A A

private theorem instantaneousEnergy_measurable (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) (hξ : IsRegularWhiteNoise l ξ P) (s T : ℝ) :
    Measurable (instantaneousEnergy ξ η d v s T) := by
  let proj (p : ℝ × (Height × Ω)) : (Ici (0 : ℝ) × Height) × Ω :=
    ((⟨max 0 p.1, le_max_left _ _⟩, p.2.1), p.2.2)
  have hproj : Measurable proj :=
    (((measurable_const.max measurable_fst).subtype_mk (h := fun _ => le_max_left _ _)).prodMk
      measurable_snd.fst).prodMk measurable_snd.snd
  have hF := (Foundations.jointTime η d v l hd hv hdl Ω ξ hξ.measurable_uncurry 0).2.2.comp hproj
  have hm := Energy.measurable_pairDensity_maximiser η
    ((ENNReal.ofReal_pos.mpr hd).trans_le hdl) hd
  have hme : Measurable (fun p : ℝ × Height =>
      pairing η d v l (maximiser p.1 p.2 0) (maximiser p.1 p.2 0)) := by
    simpa only [Energy.pairing_eq_strength_mul, pairDensity] using hm.const_mul v
  let g (p : ℝ × (Height × Ω)) :=
    (s + T - max 0 p.1, flow η d v ξ 0 (max 0 p.1) p.2.1 p.2.2)
  have hg : Measurable g :=
    (measurable_const.sub (measurable_const.max measurable_fst)).prodMk hF
  have he : instantaneousEnergy ξ η d v s T = (fun p : ℝ × Height =>
    pairing η d v l (maximiser p.1 p.2 0) (maximiser p.1 p.2 0)) ∘ g := rfl
  rw [he]
  exact hme.comp hg

public theorem measurable_integratedEnergy (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) (hξ : IsRegularWhiteNoise l ξ P) (s : ℝ)
    {T : ℝ} (hT : 0 ≤ T) :
    Measurable (fun p : Height × Ω => integratedEnergy η d v ξ s T p.1 p.2) := by
  let ρ := volume.restrict (Ioc 0 T)
  let F (p : Height × Ω) := ∫ t, instantaneousEnergy ξ η d v s T (t, p) ∂ρ
  have hF : Measurable F :=
    ((instantaneousEnergy_measurable hd hv hdl hξ s T).stronglyMeasurable
      |>.integral_prod_left' (μ := ρ)).measurable
  have he (p : Height × Ω) : F p = integratedEnergy η d v ξ s T p.1 p.2 := by
    rw [integratedEnergy, intervalIntegral.integral_of_le hT]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    simp only [instantaneousEnergy, max_eq_right ht.1.le]
  rw [← funext he]
  exact hF

private theorem pairing_nonneg (hv : 0 ≤ v) (A : Measure Plane) :
    0 ≤ pairing η d v l A A := by
  rw [Energy.pairing_eq_strength_mul]
  exact mul_nonneg hv (Energy.pairDensity_nonneg η d l A)

public theorem flow_bad_probability [IsProbabilityMeasure P] {μ : Measure Height}
    (hμ : IsStationaryLaw η d v l μ) (hξ : IsRegularWhiteNoise l ξ P)
    {u₀ s T b B : ℝ} (hw : WeakCoupling η u₀ d v) (hl : 1 ≤ l) (hlt : l < ⊤)
    (hs : 1 ≤ s) (hT : 0 < T) (hb : 0 < b) (hB : 0 ≤ B)
    (henergy : ∀ t ∈ Ioc 0 T, eLpNorm (fun h : Height =>
      pairing η d v l (maximiser (s + T - t) h 0) (maximiser (s + T - t) h 0)) 1 μ ≤
      ENNReal.ofReal B) :
    (μ.prod P) {p | b ≤ integratedEnergy η d v ξ s T p.1 p.2} ≤
      ENNReal.ofReal (B * T / b) := by
  let _ : IsProbabilityMeasure μ := hμ.1
  let ρ := volume.restrict (Ioc 0 T)
  let U := instantaneousEnergy ξ η d v s T
  have hdl := (ENNReal.ofReal_le_one.mpr hw.d_le_one).trans hl
  have hl₀ := zero_lt_one.trans_le hl
  have hU : Measurable U := instantaneousEnergy_measurable hw.d_pos hw.v_pos.le hdl hξ s T
  have hnn (t : ℝ) (p : Height × Ω) : 0 ≤ U (t, p) := pairing_nonneg hw.v_pos.le _
  have hpt (t : ℝ) (ht : t ∈ Ioc 0 T) :
      ∀ᵐ p ∂μ.prod P, U (t, p) ≤ v * (d⁻¹ ^ 2 * η.autocorr 0) := by
    rw [Measure.ae_prod_iff_ae_ae]
    · filter_upwards [hμ.2.1] with h hh
      have hF := (Foundations.flowBasic η d v l hw.d_pos hw.v_pos.le hdl hlt
        Ω P ξ hξ 0 t ht.1.le).2.2.1
      filter_upwards [hF] with ω hω
      let A := maximiser (s + T - t) (flow η d v ξ 0 t h ω) 0
      have hs' : 0 < s + T - t := by linarith only [hs, ht.2]
      let _ : IsProbabilityMeasure A :=
        Energy.probability_maximiser hl₀ hlt hs' (hω h hh.1).1 0
      simpa only [U, instantaneousEnergy, max_eq_right ht.1.le, Energy.pairing_eq_strength_mul,
        pairDensity] using mul_le_mul_of_nonneg_left
          (Energy.pairDensity_le η hw.d_pos hl₀ hdl A) hw.v_pos.le
    · exact measurableSet_le (hU.comp (measurable_const.prodMk measurable_id)) measurable_const
  have hm : Measurable (fun p : Height × Ω => integratedEnergy η d v ξ s T p.1 p.2) :=
    measurable_integratedEnergy hw.d_pos hw.v_pos.le hdl hξ s hT.le
  have hpb : ∀ᵐ p ∂μ.prod P, ∀ᵐ t ∂ρ, U (t, p) ≤ v * (d⁻¹ ^ 2 * η.autocorr 0) := by
    have H : ∀ᵐ t ∂ρ, ∀ᵐ p ∂μ.prod P, U (t, p) ≤ v * (d⁻¹ ^ 2 * η.autocorr 0) :=
      (ae_restrict_mem measurableSet_Ioc).mono hpt
    exact (Measure.ae_ae_comm (p := fun t p => U (t, p) ≤ v * (d⁻¹ ^ 2 * η.autocorr 0)) (measurableSet_le hU measurable_const)).1 H
  have heq : ∀ᵐ p ∂μ.prod P, ENNReal.ofReal (integratedEnergy η d v ξ s T p.1 p.2) =
      ∫⁻ t, ENNReal.ofReal (U (t, p)) ∂ρ := by
    filter_upwards [hpb] with p hp
    have hme := hU.comp (measurable_id.prodMk (measurable_const (a := p)))
    have hInt : Integrable (fun t => U (t, p)) ρ := by
      refine Integrable.mono' (integrable_const (v * (d⁻¹ ^ 2 * η.autocorr 0))) hme.aestronglyMeasurable ?_
      filter_upwards [hp] with t ht
      rwa [Real.norm_of_nonneg (hnn t p)]
    have he : integratedEnergy η d v ξ s T p.1 p.2 = ∫ t, U (t, p) ∂ρ := by
      rw [integratedEnergy, intervalIntegral.integral_of_le hT.le]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro t ht
      simp only [U, instantaneousEnergy, max_eq_right ht.1.le]
    rw [he, ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ fun t => hnn t p)]
  have hstationary (t : ℝ) (ht : t ∈ Ioc 0 T) :
      (∫⁻ p, ENNReal.ofReal (U (t, p)) ∂μ.prod P) ≤ ENNReal.ofReal B := by
    let r := s + T - t
    let F (h : Height) := pairing η d v l (maximiser r h 0) (maximiser r h 0)
    have hF : Measurable F := by
      have H := (Energy.measurable_pairDensity_maximiser η hl₀ hw.d_pos).comp
        (show Measurable (fun h : Height => (r, h)) from measurable_const.prodMk measurable_id)
      simpa only [F, Function.comp_def, Energy.pairing_eq_strength_mul, pairDensity] using H.const_mul v
    have hs' : 0 < r := by dsimp [r]; linarith only [ht.2, hs]
    have hstat := Energy.lintegral_stationary_observable Foundations.stationaryKernel
      hw.d_pos hw.v_pos.le hdl hlt hμ hξ ht.1.le hF.ennreal_ofReal
      (fun h hh k => by
        have H := Energy.maximiser_add_const hl₀ hlt hs' hh k
        change ENNReal.ofReal (F (h + ContinuousMap.const Plane k)) = ENNReal.ofReal (F h)
        exact congrArg (fun A => ENNReal.ofReal (pairing η d v l A A)) H)
    have hprod := lintegral_prod (μ := μ) (ν := P) (fun p : Height × Ω => ENNReal.ofReal (U (t,p)))
      ((hU.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal.aemeasurable)
    rw [hprod]
    simp only [U, instantaneousEnergy, max_eq_right ht.1.le]
    change (∫⁻ h : Height, ∫⁻ ω, ENNReal.ofReal (F (flow η d v ξ 0 t h ω)) ∂P ∂μ) ≤ _
    rw [hstat]
    have henergy' := henergy t ht
    rw [eLpNorm_one_eq_lintegral_enorm hF.aestronglyMeasurable] at henergy'
    exact (lintegral_congr fun h => (Real.enorm_eq_ofReal (pairing_nonneg hw.v_pos.le _)).symm).trans_le
      henergy'
  have hmean : (∫⁻ p : Height × Ω, ENNReal.ofReal (integratedEnergy η d v ξ s T p.1 p.2) ∂μ.prod P) ≤
      ENNReal.ofReal (B * T) := by
    rw [lintegral_congr_ae heq, ← lintegral_lintegral_swap (f := fun t p => ENNReal.ofReal (U (t,p))) hU.ennreal_ofReal.aemeasurable]
    refine (lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioc).mono hstationary)).trans_eq ?_
    rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul hB]
  have hMarkov := mul_meas_ge_le_lintegral (μ := μ.prod P) hm.ennreal_ofReal (ENNReal.ofReal b)
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_ne_zero_iff.mpr hb) ENNReal.ofReal_ne_top).mp
  rw [← ENNReal.ofReal_mul hb.le, mul_div_cancel₀ _ hb.ne']
  refine (mul_le_mul_of_nonneg_left (measure_mono ?_) bot_le).trans (hMarkov.trans hmean)
  exact fun _ hp => ENNReal.ofReal_le_ofReal hp

end KPZ.Comparison
