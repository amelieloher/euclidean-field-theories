module

import KPZ.Proofs.Common.ExpansionBounds
public import KPZ.Statements.Sec07.Matrix
import KPZ.Proofs.Sec07.Measurements.SmallStrength
import KPZ.Proofs.Foundations.WeakCoordinate.Coordinate
import KPZ.Proofs.Closed.FoundationsStationaryLaw

/-! Identification of the constant coefficients of the three entry expansions,
as in Step 1 of the proof of Proposition 7.5. -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace KPZ.Measurements
open Foundations

public theorem real_coefficients {C θ d l : ℝ} {a b : ℕ → ℝ}
    (hC : 0 ≤ C) (hd : 0 ≤ d) (hl : 0 ≤ l)
    (h : ExpansionCoefficients (fun x : ℝ => ‖x‖ₑ) 2 C θ d l a b) {j : ℕ} (hj : j ≤ 2) :
    |a j| ≤ C ∧ |a j - b j| ≤ C * (d ^ θ + l ^ (-θ)) := by
  obtain ⟨h₁, h₂⟩ := h j hj
  have hn : 0 ≤ C * (d ^ θ + l ^ (-θ)) := by positivity
  simp only [← ofReal_norm, Real.norm_eq_abs] at h₁ h₂
  exact ⟨(ENNReal.ofReal_le_ofReal_iff hC).mp h₁, (ENNReal.ofReal_le_ofReal_iff hn).mp h₂⟩

private theorem fixed_cutoff (η : Mollifier) {d u₀ : ℝ} (hd : d ∈ Ioc (0 : ℝ) 1) (hu₀ : 0 < u₀) :
    Tendsto (referenceCoupling η d) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun v => referenceCoupling η d v / v) (𝓝[>] 0) (𝓝 1) ∧
    ∀ᶠ v in 𝓝[>] (0 : ℝ), WeakCoupling η u₀ d v := by
  obtain ⟨_, _, _, _, _, _, _, _, h⟩ := weakCouplingCoordinate η
  obtain ⟨δ, C, hδ, _, hc⟩ := h d hd
  have hv : Tendsto (fun v : ℝ => v) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hratio : Tendsto (fun v => referenceCoupling η d v / v - 1) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa only [mul_zero] using hv.const_mul C)
    filter_upwards [Ioc_mem_nhdsGT hδ] with v hv
    rw [Real.norm_eq_abs]
    exact (hc v hv).2
  have hr : Tendsto (fun v => referenceCoupling η d v / v) (𝓝[>] 0) (𝓝 1) := by
    simpa only [sub_add_cancel, zero_add] using hratio.add_const 1
  have hu : Tendsto (referenceCoupling η d) (𝓝[>] 0) (𝓝 0) := by
    refine (by simpa only [mul_zero] using hr.mul hv :
      Tendsto (fun v => referenceCoupling η d v / v * v) (𝓝[>] 0) (𝓝 0)).congr' ?_
    exact (show ∀ᶠ v in 𝓝[>] (0 : ℝ), v ∈ Ioc 0 δ from Ioc_mem_nhdsGT hδ).mono fun v hv => div_mul_cancel₀ _ hv.1.ne'
  refine ⟨hu, hr, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT hδ, hu.eventually (Iic_mem_nhds hu₀)] with v hv hv'
  exact { (hc v hv).1 with coupling_le := hv' }

private theorem tends_constant_of_error {ι : Type*} {F : Filter ι} {X E : ι → ℝ} {a : ℝ}
    (he : Tendsto E F (𝓝 0)) (hb : ∀ᶠ v in F, |X v - a| ≤ E v) :
    Tendsto X F (𝓝 a) := by
  have hh : Tendsto (fun v => X v - a) F (𝓝 0) :=
    squeeze_zero_norm' (by simpa only [Real.norm_eq_abs] using hb) he
  simpa only [sub_add_cancel, zero_add] using hh.add_const a

private theorem expansion_tends {ι : Type*} {F : Filter ι} {X u : ι → ℝ} {C : ℝ} {a : ℕ → ℝ}
    (hu : Tendsto u F (𝓝 0)) (hb : ∀ᶠ v in F, |X v - (a 0 + a 1 * u v + a 2 * (u v)^2)| ≤
      C * (u v)^3) : Tendsto X F (𝓝 (a 0)) := by
  have hp : Tendsto (fun v => a 0 + a 1 * u v + a 2 * (u v)^2) F (𝓝 (a 0)) := by
    simpa only [mul_zero, add_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
      (tendsto_const_nhds.add (hu.const_mul (a 1))).add ((hu.pow 2).const_mul (a 2))
  have hr : Tendsto (fun v => X v - (a 0 + a 1 * u v + a 2 * (u v)^2)) F (𝓝 0) :=
    squeeze_zero_norm' (by simpa only [Real.norm_eq_abs] using hb)
      (by simpa only [mul_zero, zero_pow (by decide : (3 : ℕ) ≠ 0)] using (hu.pow 3).const_mul C)
  simpa only [sub_add_cancel, zero_add] using hr.add hp

public theorem leading_entries {η : Mollifier} {ψ : MatrixBump} {τ u₀ C : ℝ}
    (hτ : τ ∈ Ioc (0 : ℝ) 1) (hu₀ : 0 < u₀) (hC : 0 ≤ C)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤) {ξ : NoiseSpace l → Ω → ℝ}
    (hξ : IsRegularWhiteNoise l ξ P) {d : ℝ} (hd : d ∈ Ioc (0 : ℝ) 1)
    {s : ℝ} (hs : IsSkewNormalization η ψ d τ P ξ s) (a : Fin 3 → ℕ → ℝ)
    (ha : ∀ v, WeakCoupling η u₀ d v → ∀ μ, IsStationaryLaw η d v l μ →
      let u := referenceCoupling η d v
      let Φ := directionalHeightTest η ψ d l 0
      ∀ i : Fin 3, ExpansionError (fun x : ℝ => ‖x‖ₑ) 2 C u
        (![energyPairing η d v τ μ P ξ Φ Φ / u, variance Φ μ / u,
          directionalSkew η ψ d v τ μ P ξ / u ^ 2] i) (a i)) :
    a 0 0 = linearDirectionalEnergy η ψ d τ l 1 ∧
      a 1 0 = directionalCovariance η ψ d l 0 ∧ a 2 0 = s := by
  classical
  let u := referenceCoupling η d
  let Φ := directionalHeightTest η ψ d l 0
  have hdl : ENNReal.ofReal d ≤ l :=
    ((ENNReal.ofReal_le_ofReal hd.2).trans_eq ENNReal.ofReal_one).trans hl
  have hmu : ∀ v : ℝ, ∃ μ, IsStationaryLaw η d (max v 0) l μ := fun v =>
    (stationaryLaw η d (max v 0) l hd.1 (le_max_right _ _) hdl hlt).exists
  choose μ hμ using hmu
  have hμ' : ∀ᶠ v in 𝓝[>] (0 : ℝ), IsStationaryLaw η d v l (μ v) := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with v hv
    simpa only [max_eq_left (le_of_lt hv)] using hμ v
  obtain ⟨hu, hr, hw⟩ := fixed_cutoff η hd hu₀
  let B (v : ℝ) := energyPairing η d v τ (μ v) P ξ Φ Φ
  let D (v : ℝ) := variance Φ (μ v)
  let S (v : ℝ) := directionalSkew η ψ d v τ (μ v) P ξ
  let X (v : ℝ) (i : Fin 3) := ![B v / u v, D v / u v, S v / (u v)^2] i
  have hX (i : Fin 3) : Tendsto (fun v => X v i) (𝓝[>] 0) (𝓝 (a i 0)) := by
    apply expansion_tends hu
    filter_upwards [hw, hμ'] with v hv hμv
    exact KPZ.abs_quadratic_remainder hC hv.coupling_pos.le (ha v hv (μ v) hμv i)
  obtain ⟨M, _, hM⟩ := fixed_strength_diagonal η ψ hτ hd hl hlt
  have hv : Tendsto (fun v : ℝ => v) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hv' : Tendsto (fun v : ℝ => M * Real.sqrt v) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.sqrt_zero, mul_zero] using hv.sqrt.const_mul M
  have hXY : Tendsto (fun v => B v / v) (𝓝[>] 0) (𝓝 (linearDirectionalEnergy η ψ d τ l 1)) ∧
      Tendsto (fun v => D v / v) (𝓝[>] 0) (𝓝 (directionalCovariance η ψ d l 0)) := by
    constructor <;> apply tends_constant_of_error hv'
    · filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1), hμ'] with v hv hμv
      exact (hM Ω P ξ hξ v hv (μ v) hμv).1
    · filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1), hμ'] with v hv hμv
      exact (hM Ω P ξ hξ v hv (μ v) hμv).2
  have hXR : Tendsto (fun v => X v 0 * (u v / v)) (𝓝[>] 0) (𝓝 (a 0 0)) := by
    simpa only [mul_one] using (hX 0).mul hr
  have hYR : Tendsto (fun v => X v 1 * (u v / v)) (𝓝[>] 0) (𝓝 (a 1 0)) := by
    simpa only [mul_one] using (hX 1).mul hr
  have hZR : Tendsto (fun v => X v 2 * (u v / v)^2) (𝓝[>] 0) (𝓝 (a 2 0)) := by
    simpa only [one_pow, mul_one] using (hX 2).mul (hr.pow 2)
  refine ⟨tendsto_nhds_unique (hXR.congr' ?_) hXY.1, tendsto_nhds_unique (hYR.congr' ?_) hXY.2,
    tendsto_nhds_unique (hZR.congr' ?_) (hs μ hμ')⟩
  · filter_upwards [hw] with v hv
    change B v / u v * (u v / v) = B v / v
    have hu' : u v ≠ 0 := hv.coupling_pos.ne'
    field_simp [hu', hv.v_pos.ne']
  · filter_upwards [hw] with v hv
    change D v / u v * (u v / v) = D v / v
    have hu' : u v ≠ 0 := hv.coupling_pos.ne'
    field_simp [hu', hv.v_pos.ne']
  · filter_upwards [hw] with v hv
    change S v / (u v)^2 * (u v / v)^2 = S v / v^2
    have hu' : u v ≠ 0 := hv.coupling_pos.ne'
    field_simp [hu', hv.v_pos.ne']

end KPZ.Measurements
