module

public import KPZ.Defs.Measurements
public import KPZ.Statements.Sec05.Basic
import KPZ.Proofs.Sec06.Spread
import KPZ.Proofs.Closed.MeanVelocityPartDrift
import KPZ.Proofs.Closed.MeanVelocityPartIdentity
import KPZ.Proofs.Closed.MaximiserEnergy
import KPZ.Proofs.Closed.FoundationsStationaryUnits
import KPZ.Proofs.Closed.FoundationsStationaryMoments
import KPZ.Proofs.Foundations.Flow.Stationary.Transport
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Measurable
import KPZ.Proofs.Foundations.Maps.Torus
import KPZ.Proofs.Sec05.Value.Stationary
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! The mean velocity identity and bound from Step 3 of the proof of Proposition 6.11. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.MeasurementExpansion

open Foundations

/-- Mean spatial drift per unit time in the current units. -/
@[expose] public def velocity (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞) (μ : Measure Height) : ℝ :=
  ((∫ h : Height, cellMean l (fun x => ‖fderiv ℝ h x‖ ^ 2) ∂μ) - pairPotential η d v 0) / 2

public theorem spread_velocity {η : Mollifier} {l : ℝ≥0∞} {d v : ℝ}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace l → Ω → ℝ} {μ : Measure Height}
    (hξ : IsRegularWhiteNoise l ξ P) (hl : 1 ≤ l) (hlt : l < ⊤)
    (hd : d ∈ Ioc (0 : ℝ) 1) (hv : 0 < v) (hμ : IsStationaryLaw η d v l μ)
    (hY : Integrable (fun p : Height × Ω => valueAlong η d v ξ 2 1 p.1 0 p.2) (μ.prod P)) :
    spread μ = 1 + (velocity η d v l μ -
      ∫ p : Height × Ω, valueAlong η d v ξ 2 1 p.1 0 p.2 ∂μ.prod P) / Real.log 2 := by
  let : IsProbabilityMeasure μ := hμ.1
  have hdl : ENNReal.ofReal d ≤ l := (ENNReal.ofReal_le_one.mpr hd.2).trans hl
  have hl₀ := zero_lt_one.trans_le hl
  let F (p : Height × Ω) := flow η d v ξ 0 1 p.1 p.2
  let Y (p : Height × Ω) := valueAlong η d v ξ 2 1 p.1 0 p.2
  let S (h : Height) := smoothedHeight 1 h 0
  let T (h : Height) := smoothedHeight 2 h 0
  have hF : Measurable F := StationaryProof.measurable_flow (η := η) hd.1 hv.le hdl hξ zero_le_one
  have hζ := StationaryProof.product_noise hξ μ
  have hJ : (μ.prod P).map (center l ∘ F) = μ :=
    hμ.2.2 _ (μ.prod P) _ hζ Prod.fst measurable_fst
      (measurePreserving_fst (μ := μ) (ν := P)).map_eq
      (StationaryProof.product_indep hξ μ (Ici 0 ×ˢ univ)) 1 one_pos
  have hC : Measurable (center l ∘ F) := (Tools.continuous_center hl₀ hlt).measurable.comp hF
  have hSm (s : ℝ) : Measurable (fun h : Height => smoothedHeight s h 0) :=
    maximiserMeasurable.1.comp ((measurable_const.prodMk measurable_id).prodMk measurable_const)
  have ho := ValueProof.integrable_osc stationaryMoments hd.1 hv.le hdl hlt hμ
  have hiS : Integrable S μ :=
    ValueProof.integrable_smoothed hl₀ hlt hμ.2.1 ho one_pos
  have hiT : Integrable T μ :=
    ValueProof.integrable_smoothed hl₀ hlt hμ.2.1 ho (by norm_num)
  let A (p : Height × Ω) := S (center l (F p))
  let B (p : Height × Ω) := T p.1
  have hiA : Integrable A (μ.prod P) := by
    change Integrable (S ∘ (center l ∘ F)) _
    apply Integrable.comp_measurable _ hC
    rwa [hJ]
  have hiB : Integrable B (μ.prod P) := hiT.comp_fst P
  have hIA : (∫ p, A p ∂μ.prod P) = ∫ h, S h ∂μ := by
    exact ((integral_map hC.aemeasurable (hSm 1).aestronglyMeasurable).symm).trans
      (congrArg (fun ν : Measure Height => ∫ h, S h ∂ν) hJ)
  have hIB : (∫ p, B p ∂μ.prod P) = ∫ h, T h ∂μ := by
    simp only [B, integral_fun_fst, probReal_univ, one_smul]
  have hEq : (fun p => (Y p + B p) - A p) =ᵐ[μ.prod P]
      (fun p => cellMean l (F p) - cellMean l p.1) := by
    filter_upwards [StationaryProof.flow_periodic_of_center_law hl₀ hlt hμ hF hJ,
      Measure.quasiMeasurePreserving_fst.ae hμ.2.1] with p hp hh
    let c := -cellMean l (F p)
    have hcenter : center l (F p) = F p + ContinuousMap.const Plane c := by
      ext x
      exact sub_eq_add_neg _ _
    obtain ⟨K, hK⟩ := KPZ.Foundations.Tools.bounded_of_periodic hl₀ hlt (h := _) hp
    have hpos := HeightHeat.average_pos one_pos (F p).continuous.measurable
      (fun z => (le_abs_self (F p z)).trans (hK z)) 0
    have hshift : S (center l (F p)) = S (F p) + c := by
      rw [hcenter]
      simp only [S, smoothedHeight, ContinuousMap.add_apply, ContinuousMap.const_apply,
        Real.exp_add, ← mul_assoc, integral_mul_const, Real.log_mul hpos.ne' (Real.exp_ne_zero _),
        Real.log_exp]
    change (Y p + T p.1) - S (center l (F p)) = _
    rw [hshift, hh.2]
    have hYp : Y p = S (F p) - T p.1 := by
      simp only [Y, valueAlong, F, S, T, show (2 - 1 : ℝ) = 1 by norm_num]
    rw [hYp]
    dsimp [c]
    ring
  have hDrift := (meanVelocity_partDrift η d v l hd.1 hv.le hdl hlt μ hμ Ω P ξ hξ 1 zero_le_one).2
  change (∫ p, cellMean l (F p) - cellMean l p.1 ∂μ.prod P) = _ at hDrift
  have hYi : Integrable Y (μ.prod P) := hY
  rw [← integral_congr_ae hEq] at hDrift
  change (∫ p, ((Y + B) - A) p ∂μ.prod P) = _ at hDrift
  rw [integral_sub' (hYi.add hiB) hiA, integral_add' hYi hiB, hIA, hIB] at hDrift
  have he : (∫ h, T h - S h ∂μ) = velocity η d v l μ - ∫ p, Y p ∂μ.prod P := by
    rw [integral_sub hiT hiS]
    dsimp [velocity]
    linarith only [hDrift]
  rw [(spreadEqSmoothedHeightDifference η d v l hd.1 hd.2 hv hl hlt μ hμ).2.2.2.2.2.1]
  rw [he]

public theorem velocity_bound (η : Mollifier) :
    ∃ U C : ℝ, 0 < U ∧ 0 < C ∧
    ∀ d v, WeakCoupling η U d v → ∀ l : ℝ≥0∞, 1 ≤ l → l < ⊤ →
      ∀ μ, IsStationaryLaw η d v l μ →
        |velocity η d v l μ| ≤ C * referenceCoupling η d v := by
  obtain ⟨U, C, hU, hE⟩ := maximiserEnergy η 1 le_rfl
  let D := max C 1
  have hD : 0 < D := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨U, D, hU, hD, ?_⟩
  intro d v hw l hl hlt μ hμ
  have hdl : ENNReal.ofReal d ≤ l := (ENNReal.ofReal_le_one.mpr hw.d_le_one).trans hl
  obtain ⟨_, hP, _, hEq, hnon⟩ :=
    meanVelocity_partIdentity η d v l hw.d_pos hw.v_pos.le hdl hlt μ hμ 1 one_pos
  let f (h : Height) := pairing η d v l (maximiser 1 h 0) (maximiser 1 h 0)
  have hE₁ := (hE d v hw l hl hlt μ hμ 1 (by unfold IsAdmissibleTime; norm_num)).2
  rw [ENNReal.ofReal_one] at hE₁
  have he : (∫ h, |f h| ∂μ) ≤ D * referenceCoupling η d v := by
    have hn := ENNReal.toReal_mono ENNReal.ofReal_ne_top hE₁
    rw [toReal_eLpNorm, lpNorm_one_eq_integral_norm hP.aestronglyMeasurable] at hn
    simp only [Real.norm_eq_abs, ENNReal.toReal_ofReal'] at hn
    exact hn.trans (max_le (mul_le_mul_of_nonneg_right (le_max_left _ _) hw.coupling_pos.le)
      (mul_nonneg hD.le hw.coupling_pos.le))
  have hle : (∫ h, f h ∂μ) ≤ D * referenceCoupling η d v :=
    (integral_mono hP hP.abs (fun _ => le_abs_self _)).trans he
  have hgrad : 0 ≤ ∫ h : Height, ‖fderiv ℝ (smoothedHeight 1 h) 0‖ ^ 2 ∂μ :=
    integral_nonneg fun _ => sq_nonneg _
  rw [velocity, abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg hnon (by norm_num))]
  linarith only [hgrad, hEq, hle, mul_nonneg hD.le hw.coupling_pos.le]

end KPZ.MeasurementExpansion
