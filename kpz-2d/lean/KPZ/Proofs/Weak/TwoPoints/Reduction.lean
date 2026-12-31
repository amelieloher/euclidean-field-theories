module

public import KPZ.Statements.Weak.TwoPointsSteps
import KPZ.Proofs.Weak.TwoPoints.Uniqueness
import KPZ.Proofs.Weak.TwoPoints.Tests
import KPZ.Proofs.Sec06.OneStep.Adjoint
import KPZ.Proofs.Sec06.OneStep.Projected
import KPZ.Proofs.Sec06.Expansion.CoefficientLimit
import KPZ.Proofs.Foundations.Noise.Existence
import KPZ.Proofs.Foundations.Noise.RegularVersion
import KPZ.Proofs.Foundations.WeakCoordinate.Coordinate
import KPZ.Proofs.Closed.FoundationsStationaryLaw
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Paper 1, Remark 6.7: reduction to the two steps

Remark 6.7 (`KPZ.Weak.TwoPoints.Stmt`) follows from the integrability of the density
`p_1(y) p_1(z) a(y,z)`, the identification of the coefficient of order one at fixed cutoff and side
(`KPZ.Weak.TwoPoints.FixedCutoff.Stmt`) and the limit of these coefficients
(`KPZ.Weak.TwoPoints.Limit.Stmt`). The argument is the uniqueness of coefficients and of their
limits (`paper-weak/sections/06-expansion.tex:79-83`): at fixed `d, l`, `u → 0` as `v → 0`, so the
coefficient of order one is the limit of `u⁻¹ (E[m_1^{⊗2}] - p_1^{⊗2})`; and `π_l B_1` is within
`C (d^θ + l^{-θ})` of it, so `B_1` and the limit measure have the same integrals of bounded
continuous tests.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology BoundedContinuousFunction

namespace KPZ.Weak.TwoPoints

open Expansion

private theorem abs_integrateSigned_le {n : ℕ} (ρ : PositionMeasures n)
    {f : (Fin n → Plane) → ℝ} {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ X, |f X| ≤ M) :
    |integrateSigned ρ f| ≤ M * tv ρ := by
  have h := OneStep.signedIntegral_bound ρ (b := fun _ => M) hM
  rw [lintegral_const, ← ordinaryVariation_mass] at h
  have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (weightedVariation_ne_top ρ)) h
  rwa [ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hM0] at h'

private theorem exists_regularNoise (l : ℝ≥0∞) (hl : 0 < l) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (ξ : NoiseSpace l → Ω → ℝ),
      IsProbabilityMeasure P ∧ IsRegularWhiteNoise l ξ P := by
  obtain ⟨Ω, mΩ, P, ξ, hP, hξ⟩ := Foundations.whiteNoiseExists l hl
  obtain ⟨ζ, hζ, _⟩ := Foundations.regularVersion l Ω P ξ hξ
  exact ⟨Ω, mΩ, P, ζ, hP, hζ⟩

/-- At fixed `d`, the reference coupling tends to `0⁺` as `v → 0⁺`, and the weak range holds
for small `v > 0`. -/
private theorem coupling_small (η : Mollifier) {uStar : ℝ} (huStar : 0 < uStar) {d : ℝ}
    (hd : 0 < d) (hd1 : d ≤ 1) :
    Tendsto (fun v => referenceCoupling η d v) (𝓝[>] 0) (𝓝[>] 0) ∧
      ∀ᶠ v in 𝓝[>] (0 : ℝ), WeakCoupling η uStar d v := by
  obtain ⟨u₀, -, -, -, -, -, -, -, hsmall⟩ := Foundations.weakCouplingCoordinate η
  obtain ⟨δ, C', hδ, hC', hv⟩ := hsmall d ⟨hd, hd1⟩
  have hev : ∀ᶠ v in 𝓝[>] (0 : ℝ), v ∈ Set.Ioc 0 δ := Ioc_mem_nhdsGT hδ
  have hup : ∀ᶠ v in 𝓝[>] (0 : ℝ), referenceCoupling η d v ≤ v + C' * v ^ 2 := by
    filter_upwards [hev] with v hv'
    obtain ⟨-, hr⟩ := hv v hv'
    have h1 : referenceCoupling η d v / v ≤ 1 + C' * v := by linarith [(abs_le.1 hr).2]
    rw [div_le_iff₀ hv'.1] at h1
    nlinarith
  have hpos : ∀ᶠ v in 𝓝[>] (0 : ℝ), 0 < referenceCoupling η d v := by
    filter_upwards [hev] with v hv'
    exact (hv v hv').1.coupling_pos
  have hlim : Tendsto (fun v : ℝ => v + C' * v ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun v : ℝ => v + C' * v ^ 2) (𝓝 0) (𝓝 (0 + C' * 0 ^ 2)) :=
      (continuous_id.add (continuous_const.mul (continuous_pow 2))).tendsto 0
    rw [zero_add, zero_pow two_ne_zero, mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hu : Tendsto (fun v => referenceCoupling η d v) (𝓝[>] 0) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (hpos.mono fun _ h => h.le) hup
  refine ⟨tendsto_nhdsWithin_iff.2 ⟨hu, hpos⟩, ?_⟩
  filter_upwards [hev, hu.eventually (eventually_le_nhds huStar)] with v hv' hle
  obtain ⟨w, -⟩ := hv v hv'
  exact ⟨w.d_pos, w.d_le_one, w.v_pos, w.below_pole, w.coupling_pos, hle⟩

/-- **The coefficient of order one at fixed cutoff and side.** Given the identification of
Step 1, every expansion of `E[m_1^{⊗2}]` of order `k ≥ 1` has the coefficient of order one
`twoPointsTorusFirstOrder η d l`. -/
public theorem coefficient_one_eq (h1 : TwoPoints.FixedCutoff.Stmt) (η : Mollifier) {k : ℕ}
    (hk : 1 ≤ k) {uStar C : ℝ} (huStar : 0 < uStar) (hC : 0 < C)
    (A : ℕ → SignedMeasure (Fin 2 → Plane)) {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1)
    {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤)
    (hA : ∀ j ≤ k, weightedVariation 1 (A j) ≤ ENNReal.ofReal C)
    (herr : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
      ∀ v : ℝ, WeakCoupling η uStar d v →
      ∀ μ : Measure Height, IsStationaryLaw η d v l μ →
      ∃ ν : SignedMeasure (Fin 2 → Plane),
        IsObservation η d v μ P ξ 0 (densityShape 2) ν ∧
        ExpansionError (weightedVariation 1) k C (referenceCoupling η d v) ν A) :
    A 1 = twoPointsTorusFirstOrder η d l := by
  classical
  obtain ⟨Ω, mΩ, P, ξ, hP, hξ⟩ := exists_regularNoise l (zero_lt_one.trans_le hl)
  obtain ⟨hu, hwc⟩ := coupling_small η huStar hd hd1
  have hdl : ENNReal.ofReal d ≤ l := (ENNReal.ofReal_le_one.2 hd1).trans hl
  let μ : ℝ → Measure Height := fun v =>
    if hv : 0 ≤ v then (Foundations.stationaryLaw η d v l hd hv hdl hlt).exists.choose else 0
  have hμ : ∀ᶠ v in 𝓝[>] (0 : ℝ), IsStationaryLaw η d v l (μ v) := by
    filter_upwards [self_mem_nhdsWithin] with v (hv : 0 < v)
    rw [show μ v = _ from dite_eq_left hv.le]
    exact (Foundations.stationaryLaw η d v l hd hv.le hdl hlt).exists.choose_spec
  let ν : ℝ → SignedMeasure (Fin 2 → Plane) := fun v =>
    if h : WeakCoupling η uStar d v ∧ IsStationaryLaw η d v l (μ v) then
      (herr Ω P ξ hξ v h.1 (μ v) h.2).choose else 0
  have hν : ∀ᶠ v in 𝓝[>] (0 : ℝ), IsObservation η d v (μ v) P ξ 0 (densityShape 2) (ν v) ∧
      ExpansionError (weightedVariation 1) k C (referenceCoupling η d v) (ν v) A := by
    filter_upwards [hwc, hμ] with v hw hs
    rw [show ν v = _ from dite_eq_left (And.intro hw hs)]
    exact (herr Ω P ξ hξ v hw (μ v) hs).choose_spec
  have hT := h1 η Ω P l ξ hξ hl hlt d hd hd1 μ ν hμ (hν.mono fun _ h => h.1)
  have hT' : Tendsto (fun v => tv ((referenceCoupling η d v)⁻¹ • (ν v - twoPointsTorusFree l) -
      twoPointsTorusFirstOrder η d l)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [tv, Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hT
  have hA' : ∀ j ≤ k, tv (A j) ≤ C := fun j hj => by
    simpa only [tv, ENNReal.toReal_ofReal hC.le] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top (hA j hj)
  have herr' : ∀ᶠ v in 𝓝[>] (0 : ℝ), tv (ν v - expansionPolynomial k (referenceCoupling η d v) A)
      ≤ C * referenceCoupling η d v ^ (k + 1) := by
    filter_upwards [hν, hwc] with v hv hw
    have h0 : 0 ≤ C * referenceCoupling η d v ^ (k + 1) :=
      mul_nonneg hC.le (pow_pos hw.coupling_pos _).le
    simpa only [tv, ENNReal.toReal_ofReal h0] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hv.2
  exact (coefficients_of_tendsto hk hA' hu herr' hT').2

/-- **Remark 6.7 of paper 1 from its two steps.** -/
public theorem twoPoints_of_integrable_of_steps (hI : Integrable twoPointsDensity) (h1 : TwoPoints.FixedCutoff.Stmt)
    (h2 : TwoPoints.Limit.Stmt) : TwoPoints.Stmt := by
  refine ⟨hI, ?_⟩
  intro η k hk uStar θ C huStar hθ hC A B hcoef herr
  have hA1 : ∀ d : ℝ, 0 < d → d ≤ 1 → ∀ L : ℝ, 1 ≤ L →
      A d (ENNReal.ofReal L) 1 = twoPointsTorusFirstOrder η d (ENNReal.ofReal L) := by
    intro d hd hd1 L hL
    have hl : 1 ≤ ENNReal.ofReal L := ENNReal.one_le_ofReal.2 hL
    exact coefficient_one_eq h1 η hk huStar hC (A d (ENNReal.ofReal L)) hd hd1 hl
      ENNReal.ofReal_lt_top (fun j hj => ((hcoef d hd hd1 _ hl ENNReal.ofReal_lt_top).2 j hj).1)
      (fun Ω _ P _ ξ hξ v hv μ hμ => herr Ω P _ ξ hξ hl ENNReal.ofReal_lt_top d v hv μ hμ)
  apply signed_ext_of_bcf
  intro f
  have hM : ∀ X, |f X| ≤ ‖f‖ := fun X => by
    simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm X
  have hfm : Measurable f := f.continuous.measurable
  let T := fun p : ℝ × ℝ => integrateSigned (twoPointsTorusFirstOrder η p.1 (ENNReal.ofReal p.2)) f
  let Q := fun p : ℝ × ℝ =>
    integrateSigned ((B 1).map (projectPositions (ENNReal.ofReal p.2))) f
  have hT : Tendsto T (𝓝[>] 0 ×ˢ atTop) (𝓝 (integrateSigned twoPointsLimit f)) :=
    h2 η f f.continuous ⟨‖f‖, hM⟩
  have hQ : Tendsto Q (𝓝[>] 0 ×ˢ atTop) (𝓝 (integrateSigned (B 1) f)) :=
    (tendsto_integrateSigned_project (B 1) f.continuous hM).comp tendsto_snd
  have hbound : Tendsto (fun p : ℝ × ℝ => ‖f‖ * (C * (p.1 ^ θ + p.2 ^ (-θ))))
      (𝓝[>] 0 ×ˢ atTop) (𝓝 0) := by
    have ha : Tendsto (fun p : ℝ × ℝ => p.1 ^ θ) (𝓝[>] 0 ×ˢ atTop) (𝓝 0) := by
      have h := (Real.continuousAt_rpow_const 0 θ (Or.inr hθ.le)).tendsto
      rw [Real.zero_rpow hθ.ne'] at h
      exact h.comp ((tendsto_fst).mono_right nhdsWithin_le_nhds)
    have hb : Tendsto (fun p : ℝ × ℝ => p.2 ^ (-θ)) (𝓝[>] 0 ×ˢ atTop) (𝓝 0) :=
      (tendsto_rpow_neg_atTop hθ).comp tendsto_snd
    simpa only [add_zero, mul_zero] using ((ha.add hb).const_mul C).const_mul ‖f‖
  have hdiff : Tendsto (fun p => T p - Q p) (𝓝[>] 0 ×ˢ atTop) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hbound
    have hev : ∀ᶠ p : ℝ × ℝ in 𝓝[>] 0 ×ˢ atTop, p.1 ∈ Set.Ioc 0 1 ∧ 1 ≤ p.2 :=
      (show ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Set.Ioc 0 1 from Ioc_mem_nhdsGT one_pos).prod_mk
        (eventually_ge_atTop 1)
    filter_upwards [hev] with p hp
    obtain ⟨⟨hd, hd1⟩, hL⟩ := hp
    have hl : 1 ≤ ENNReal.ofReal p.2 := ENNReal.one_le_ofReal.2 hL
    have hc := ((hcoef p.1 hd hd1 _ hl ENNReal.ofReal_lt_top).2 1 hk).2
    rw [hA1 p.1 hd hd1 p.2 hL, ENNReal.toReal_ofReal (zero_le_one.trans hL)] at hc
    have hc' : tv (twoPointsTorusFirstOrder η p.1 (ENNReal.ofReal p.2) -
        (B 1).map (projectPositions (ENNReal.ofReal p.2))) ≤ C * (p.1 ^ θ + p.2 ^ (-θ)) := by
      have h0 : 0 ≤ C * (p.1 ^ θ + p.2 ^ (-θ)) := mul_nonneg hC.le (add_nonneg
        (Real.rpow_nonneg hd.le _) (Real.rpow_nonneg (zero_le_one.trans hL) _))
      simpa only [tv, ENNReal.toReal_ofReal h0] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hc
    have hsub : T p - Q p = integrateSigned (twoPointsTorusFirstOrder η p.1 (ENNReal.ofReal p.2) -
        (B 1).map (projectPositions (ENNReal.ofReal p.2))) f :=
      (VectorMeasure.integral_sub_vectorMeasure (OneStep.signedIntegrable_bdd _ hfm hM)
        (OneStep.signedIntegrable_bdd _ hfm hM)).symm
    rw [Real.norm_eq_abs, hsub]
    exact (abs_integrateSigned_le _ (norm_nonneg f) hM).trans
      (mul_le_mul_of_nonneg_left hc' (norm_nonneg f))
  have hT' : Tendsto T (𝓝[>] 0 ×ˢ atTop) (𝓝 (integrateSigned (B 1) f)) := by
    simpa only [add_zero, add_sub_cancel] using hQ.add hdiff
  exact tendsto_nhds_unique hT' hT

end KPZ.Weak.TwoPoints
