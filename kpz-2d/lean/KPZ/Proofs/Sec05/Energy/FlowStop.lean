module

import KPZ.Proofs.Common.Coupling
public import KPZ.Proofs.Sec05.Energy.Admissible
public import KPZ.Statements.Sec05.Stopped
import KPZ.Proofs.Sec05.Energy.Basic
import KPZ.Proofs.Sec05.Kernel.Coupling
import KPZ.Proofs.Sec05.Energy.Stopping
import KPZ.Proofs.Sec05.Energy.Stationary
import KPZ.Proofs.Closed.FoundationsFlowBasic
import KPZ.Proofs.Foundations.Flow.Adapted.JointTime
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Measurable

/-!
# The bad event for a stationary evolution

This specializes the excess bound to the energy of the fixed-time flow
in Step 2 of the proof of Proposition 5.10.
-/

open Filter MeasureTheory Set
open scoped ENNReal

namespace KPZ.Energy

variable {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
variable {ξ : NoiseSpace l → Ω → ℝ}

@[expose] public noncomputable def flowEnergy (η : Mollifier) (d v : ℝ) (T : ℝ)
    (ξ : NoiseSpace l → Ω → ℝ) (t : ℝ) (h : Height) (ω : Ω) : ℝ :=
  let m := maximiser (1 + T - t) (flow η d v ξ 0 t h ω) 0
  pairing η d v l m m

private theorem measurable_clamped_energy (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) (hξ : IsRegularWhiteNoise l ξ P) (T : ℝ) :
    Measurable (fun p : ℝ × (Height × Ω) => flowEnergy η d v T ξ (max 0 p.1) p.2.1 p.2.2) := by
  let proj (p : ℝ × (Height × Ω)) : (Ici (0 : ℝ) × Height) × Ω :=
    ((⟨max 0 p.1, le_max_left _ _⟩, p.2.1), p.2.2)
  have hproj : Measurable proj :=
    (((measurable_const.max measurable_fst).subtype_mk (h := fun _ => le_max_left _ _)).prodMk
      measurable_snd.fst).prodMk measurable_snd.snd
  have hF := (Foundations.jointTime η d v l hd hv hdl Ω ξ hξ.measurable_uncurry 0).2.2.comp hproj
  have hm := measurable_pairDensity_maximiser η
    ((ENNReal.ofReal_pos.mpr hd).trans_le hdl) hd
  have hme : Measurable (fun p : ℝ × Height =>
      pairing η d v l (maximiser p.1 p.2 0) (maximiser p.1 p.2 0)) := by
    simpa only [pairing_eq_strength_mul, pairDensity] using hm.const_mul v
  let g (p : ℝ × (Height × Ω)) :=
    (1 + T - max 0 p.1, flow η d v ξ 0 (max 0 p.1) p.2.1 p.2.2)
  have hg : Measurable g :=
    (measurable_const.sub (measurable_const.max measurable_fst)).prodMk hF
  have H := hme.comp hg
  simpa only [Function.comp_def, flowEnergy, g] using H

public theorem measurable_bad_probability [IsProbabilityMeasure P] (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) (hξ : IsRegularWhiteNoise l ξ P)
    {T : ℝ} (hT : 0 < T) (b : ℝ) :
    Measurable (fun h : Height => P {ω | b ≤ ∫ t in (0 : ℝ)..T, flowEnergy η d v T ξ t h ω}) := by
  let I (p : Height × Ω) :=
    ∫ t in Ioc (0 : ℝ) T, flowEnergy η d v T ξ (max 0 t) p.1 p.2
  have hi : Measurable I :=
    ((measurable_clamped_energy hd hv hdl hξ T).stronglyMeasurable.integral_prod_left'
      (μ := volume.restrict (Ioc (0 : ℝ) T))).measurable
  have he (h : Height) (ω : Ω) : I (h, ω) = ∫ t in (0 : ℝ)..T, flowEnergy η d v T ξ t h ω := by
    rw [intervalIntegral.integral_of_le hT.le]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    dsimp only [I]
    rw [max_eq_right ht.1.le]
  have H := measurable_measure_prodMk_left (ν := P) (measurableSet_le measurable_const hi
    (f := fun _ => b))
  convert H using 1
  funext h
  congr 1
  ext ω
  exact iff_of_eq (congrArg (fun z => b ≤ z) (he h ω).symm)

public theorem stationary_bad_probability [IsProbabilityMeasure P]
    (hK : Foundations.StationaryKernel.Stmt) (hI : Foundations.StationaryInvariance.Stmt)
    {u₀ : ℝ} (hw : WeakCoupling η u₀ d v) (hl : 1 ≤ l) (hlt : l < ⊤)
    {μ : Measure Height} (hμ : IsStationaryLaw η d v l μ) (hξ : IsRegularWhiteNoise l ξ P)
    {T b α M : ℝ} (hT : 0 < T) (hT₁ : T ≤ 1) (hb : 0 < b) (hα : 1 < α) (hM : 0 ≤ M)
    (hstrength : v * gammaFactor η d v d ≤ referenceCoupling η d v)
    (htail : ∀ t > 0, μ {h | t < normalizedDensity η d v l 1 d h} ≤ ENNReal.ofReal (M / t ^ α)) :
    (∫⁻ h, P {ω | b ≤ ∫ t in (0 : ℝ)..T, flowEnergy η d v T ξ t h ω} ∂μ) ≤
      ENNReal.ofReal (timeExcessConstant α * (b / 2) ^ (-α) * M *
        (referenceCoupling η d v * T) ^ α) := by
  let _ : IsProbabilityMeasure μ := hμ.1
  let u := referenceCoupling η d v
  let a := b / 2
  let K := a / (u * T)
  let c : Measure ℝ := volume.restrict (Ioc 0 T)
  have hu : 0 < u := hw.coupling_pos
  have ha : 0 < a := by dsimp [a]; positivity
  have hK₀ : 0 < K := div_pos ha (mul_pos hu hT)
  have hl₀ := zero_lt_one.trans_le hl
  have hdl : ENNReal.ofReal d ≤ l := (ENNReal.ofReal_le_one.mpr hw.d_le_one).trans hl
  let U (t : ℝ) (p : Height × Ω) := flowEnergy η d v T ξ (max 0 t) p.1 p.2
  let E (p : ℝ × (Height × Ω)) :=
    ENNReal.ofReal (max (U p.1 p.2 - b / (2 * T)) 0)
  have hU : Measurable (Function.uncurry U) :=
    measurable_clamped_energy hw.d_pos hw.v_pos.le hdl hξ T
  have hE : Measurable E := ((hU.sub_const _).max measurable_const).ennreal_ofReal
  have hnn (t : ℝ) (h : Height) (ω : Ω) : 0 ≤ U t (h, ω) := by
    simpa only [U, flowEnergy, pairing_eq_strength_mul, pairDensity] using
      mul_nonneg hw.v_pos.le (pairDensity_nonneg η d l
        (maximiser (1 + T - max 0 t) (flow η d v ξ 0 (max 0 t) h ω) 0))
  have hbound (h : Height) (hh : IsPeriodic l h) (t : ℝ) (ht : t ∈ Ioc 0 T) :
      ∀ᵐ ω ∂P, U t (h, ω) ≤ v * (d⁻¹ ^ 2 * η.autocorr 0) := by
    have hF := (Foundations.flowBasic η d v l hw.d_pos hw.v_pos.le hdl hlt
      Ω P ξ hξ 0 t ht.1.le).2.2.1
    filter_upwards [hF] with ω hω
    let m := maximiser (1 + T - t) (flow η d v ξ 0 t h ω) 0
    have hs : 0 < 1 + T - t := by linarith only [ht.2]
    let _ : IsProbabilityMeasure m := probability_maximiser hl₀ hlt hs (hω h hh).1 _
    simpa only [U, max_eq_right ht.1.le, flowEnergy, pairing_eq_strength_mul, pairDensity] using
      mul_le_mul_of_nonneg_left (pairDensity_le η hw.d_pos hl₀ hdl m) hw.v_pos.le
  let bad (h : Height) := P {ω | b ≤ ∫ t in (0 : ℝ)..T, flowEnergy η d v T ξ t h ω}
  have hbadm : Measurable bad := measurable_bad_probability hw.d_pos hw.v_pos.le hdl hξ hT b
  have hpoint : ENNReal.ofReal a * (∫⁻ h, bad h ∂μ) ≤
      ∫⁻ h, ∫⁻ t, ∫⁻ ω, E (t, h, ω) ∂P ∂c ∂μ := by
    rw [← lintegral_const_mul _ hbadm]
    apply lintegral_mono_ae
    filter_upwards [hμ.2.1] with h hh
    have hm : Measurable (fun p : ℝ × Ω => U p.1 (h, p.2)) := by
      have H := hU.comp (show Measurable (fun p : ℝ × Ω => (p.1, h, p.2)) from
        measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
      simpa only [Function.comp_def, Function.uncurry_apply_pair] using H
    have he (ω : Ω) : (∫ t in (0 : ℝ)..T, U t (h, ω)) =
        ∫ t in (0 : ℝ)..T, flowEnergy η d v T ξ t h ω := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hT.le] at ht
      simp only [U, max_eq_right ht.1]
    simpa only [he] using stopping_excess hT hb hm (fun p => hnn p.1 h p.2) (hbound h hh.1)
  have hswap : (∫⁻ h, ∫⁻ t, ∫⁻ ω, E (t, h, ω) ∂P ∂c ∂μ) =
      ∫⁻ t, ∫⁻ h, ∫⁻ ω, E (t, h, ω) ∂P ∂μ ∂c := by
    let f (p : (Height × ℝ) × Ω) : ℝ × (Height × Ω) := (p.1.2, p.1.1, p.2)
    have hf : Measurable f := measurable_fst.snd.prodMk
      (measurable_fst.fst.prodMk measurable_snd)
    exact lintegral_lintegral_swap ((hE.comp hf).lintegral_prod_right' (ν := P)).aemeasurable
  have hfixed (t : ℝ) (ht : t ∈ Ioc 0 T) :
      (∫⁻ h, ∫⁻ ω, E (t, h, ω) ∂P ∂μ) ≤
        ENNReal.ofReal (u * (timeExcessConstant α * M * K ^ (1 - α))) := by
    let s := 1 + T - t
    let F (h : Height) := ENNReal.ofReal
      (max (v * pairDensity η l d (maximiser s h 0) - b / (2 * T)) 0)
    have hs₁ : 1 ≤ s := by dsimp [s]; linarith only [ht.2]
    have hs₄ : s ≤ 4 := by dsimp [s]; linarith only [hT₁, ht.1]
    have hs₀ := zero_lt_one.trans_le hs₁
    have hF : Measurable F := by
      have H := (measurable_pairDensity_maximiser η hl₀ hw.d_pos).comp
        (show Measurable (fun h : Height => (s, h)) from measurable_const.prodMk measurable_id)
      exact (((H.const_mul v).sub_const _).max measurable_const).ennreal_ofReal
    have hstat := lintegral_stationary_observable hK hw.d_pos hw.v_pos.le hdl hlt hμ hξ
      ht.1.le hF (fun h hh k => by unfold F; rw [maximiser_add_const hl₀ hlt hs₀ hh k])
    have he (h : Height) (ω : Ω) : E (t, h, ω) = F (flow η d v ξ 0 t h ω) := by
      simp only [E, U, max_eq_right ht.1.le, flowEnergy, pairing_eq_strength_mul, F, s, pairDensity]
    simp_rw [he, hstat]
    rw [ENNReal.ofReal_mul hu.le]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (admissible_excess hI hw hl hlt hμ le_rfl hw.d_le_one ⟨hs₁, Or.inl hs₄⟩
        hα hM hK₀ htail) bot_le)
    have hm := (((measurable_normalizedDensity η d v hl₀ s hw.d_pos).sub_const K).max
      (measurable_const (a := (0 : ℝ)))).ennreal_ofReal
    rw [← lintegral_const_mul _ hm]
    apply lintegral_mono
    intro h
    let R := pairDensity η l d (maximiser s h 0)
    let γ := gammaFactor η d v d
    have hγ : 0 < γ := zero_lt_one.trans_le (KPZ.one_le_gammaFactor hw hw.d_le_one)
    have hR : 0 ≤ R := pairDensity_nonneg η d l _
    have h1 : v * R ≤ u * (R / γ) := by
      have H := mul_le_mul_of_nonneg_right hstrength (div_nonneg hR hγ.le)
      rwa [mul_assoc, ← mul_div_assoc, mul_div_cancel_left₀ R hγ.ne'] at H
    change F h ≤ ENNReal.ofReal u * ENNReal.ofReal (max (R / γ - K) 0)
    rw [← ENNReal.ofReal_mul hu.le]
    apply ENNReal.ofReal_le_ofReal
    change max (v * R - b / (2 * T)) 0 ≤ u * max (R / γ - K) 0
    rw [mul_max_of_nonneg _ _ hu.le, mul_zero, mul_sub,
      show u * K = b / (2 * T) by dsimp [K, a]; field_simp]
    exact max_le_max (sub_le_sub_right h1 _) le_rfl
  rw [hswap] at hpoint
  have hfin : ENNReal.ofReal a * (∫⁻ h, bad h ∂μ) ≤
      ENNReal.ofReal (T * (u * (timeExcessConstant α * M * K ^ (1 - α)))) := by
    refine hpoint.trans ((lintegral_mono_ae (g := fun _ =>
      ENNReal.ofReal (u * (timeExcessConstant α * M * K ^ (1 - α)))) ?_).trans_eq ?_)
    · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0 : ℝ)) (b := T))]
        with t ht
      exact hfixed t ht
    · simp only [lintegral_const, c, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
      rw [← ENNReal.ofReal_mul (show 0 ≤ u * (timeExcessConstant α * M * K ^ (1 - α)) by
        exact mul_nonneg hu.le (mul_nonneg (mul_nonneg (timeExcessConstant_pos hα).le hM)
          (Real.rpow_nonneg hK₀.le _))), mul_comm]
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_ne_zero_iff.mpr ha)
    ENNReal.ofReal_ne_top).mp
  rw [← ENNReal.ofReal_mul ha.le]
  refine hfin.trans_eq (congrArg ENNReal.ofReal ?_)
  rw [show (b / 2) = a from rfl, show referenceCoupling η d v = u from rfl]
  dsimp only [K]
  rw [Real.div_rpow ha.le (mul_nonneg hu.le hT.le)]
  have he (x : ℝ) (hx : 0 < x) : x / x ^ (1 - α) = x ^ α := by
    conv_lhs => arg 1; rw [← Real.rpow_one x]
    rw [← Real.rpow_sub hx]
    congr 1
    ring
  have he' : a ^ (-α) * a = a ^ (1 - α) := by
    rw [← Real.rpow_add_one ha.ne']
    congr 1
    ring
  rw [show T * (u * (timeExcessConstant α * M *
       (a ^ (1 - α) / (u * T) ^ (1 - α)))) =
      timeExcessConstant α * M * a ^ (1 - α) * ((u * T) / (u * T) ^ (1 - α)) by ring,
    he _ (mul_pos hu hT), ← he']
  ring

end KPZ.Energy
