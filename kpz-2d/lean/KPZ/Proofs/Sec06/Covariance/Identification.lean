module

public import KPZ.Statements.Sec06.Covariance
import KPZ.Proofs.Sec06.Covariance.Limits
import KPZ.Proofs.Closed.SmoothedCovarianceFirstOrder
import KPZ.Proofs.Closed.FoundationsStationaryLaw
import KPZ.Proofs.Foundations.Flow.Stationary.Tools
import KPZ.Proofs.Foundations.WeakCoordinate.Coordinate
import KPZ.Proofs.Foundations.MeasurementIntegrals
import Mathlib.Analysis.SpecificLimits.Basic

/-! Identification of the first coefficient and measurability on each
admissible cutoff and period, Step 2 of the proof of Lemma 6.10. -/

open Filter MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal Topology

namespace KPZ.CovarianceExpansion

open Foundations

private theorem fixed_cutoff_coupling (η : Mollifier) {d : ℝ} (hd : d ∈ Ioc (0 : ℝ) 1) :
    Tendsto (referenceCoupling η d) (𝓝[>] 0) (𝓝 0) ∧
      ∀ᶠ v in 𝓝[>] (0 : ℝ), 0 < referenceCoupling η d v := by
  obtain ⟨u, _, _, _, _, _, _, _, h⟩ := weakCouplingCoordinate η
  obtain ⟨δ, C, hδ, hC, hc⟩ := h d hd
  have hsmall : ∀ᶠ v in 𝓝[>] (0 : ℝ), v ∈ Ioc (0 : ℝ) δ := by
    exact (inter_mem self_mem_nhdsWithin
      (nhdsWithin_le_nhds ((Iic_mem_nhds hδ) : Iic δ ∈ 𝓝 (0 : ℝ))))
  have he : ∀ᶠ v in 𝓝[>] (0 : ℝ), referenceCoupling η d v / v * v = referenceCoupling η d v :=
    hsmall.mono fun v hv => div_mul_cancel₀ _ hv.1.ne'
  have hv : Tendsto (fun v : ℝ => v) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hratio : Tendsto (fun v => referenceCoupling η d v / v - 1) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa only [mul_zero] using hv.const_mul C)
    exact hsmall.mono fun v hv => by rw [Real.norm_eq_abs]; exact (hc v hv).2
  have hratio' : Tendsto (fun v => referenceCoupling η d v / v) (𝓝[>] 0) (𝓝 1) := by
    simpa only [sub_add_cancel, zero_add] using hratio.add_const 1
  exact ⟨(by simpa only [mul_zero] using (hratio'.mul hv).congr' he),
    hsmall.mono fun v hv => (hc v hv).1.coupling_pos⟩

private theorem fixed_cutoff_weak (η : Mollifier) {d u : ℝ} (hd : d ∈ Ioc (0 : ℝ) 1)
    (hu : 0 < u) :
    ∀ᶠ v in 𝓝[>] (0 : ℝ), WeakCoupling η u d v := by
  obtain ⟨u', _, _, _, _, _, _, _, h⟩ := weakCouplingCoordinate η
  obtain ⟨δ, _, hδ, _, hc⟩ := h d hd
  have hsmall : ∀ᶠ v in 𝓝[>] (0 : ℝ), v ∈ Ioc (0 : ℝ) δ :=
    inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iic_mem_nhds hδ))
  filter_upwards [hsmall, (fixed_cutoff_coupling η hd).1.eventually (Iic_mem_nhds hu)] with v hv hUv
  exact { (hc v hv).1 with coupling_le := hUv }

private theorem tends_pos_sequence :
    Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[>] (0 : ℝ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩
  exact Eventually.of_forall fun _ => div_pos one_pos (by positivity)

/-- The coefficient of order one is the linear covariance, and each
coefficient is jointly measurable on the admissible time strip. -/
public theorem identify_coefficients (η : Mollifier) (k : ℕ) (hk : 1 ≤ k)
    (u₀ : ℝ) (hu₀ : 0 < u₀)
    (d : ℝ) (hd : d ∈ Ioc (0 : ℝ) 1) (l : ℝ≥0∞) (hl : 1 ≤ l) (hlt : l < ⊤)
    (A : ℕ → ℝ × Plane → ℝ)
    (hA₀ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y, A 0 (t, y) = 0)
    (hLocal : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y : Plane, ∃ C : ℝ,
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
      ∀ v, WeakCoupling η u₀ d v → ∀ μ, IsStationaryLaw η d v l μ →
      let u := referenceCoupling η d v
      u * Real.log (1 + torusNorm l y) ≤ 1 →
      |stationaryMeanCovariance η d v μ P ξ t 1 0 y -
        expansionPolynomial k u (fun j => A j (t, y))| ≤ C * u ^ (k + 1)) :
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ y, A 1 (t, y) = linearSmoothedCovariance η d l t y) ∧
    ∀ j ≤ k, Measurable (fun z : Icc (0 : ℝ) 1 × Plane => A j (z.1, z.2)) := by
  classical
  have hdl := (ENNReal.ofReal_le_one.mpr hd.2).trans hl
  obtain ⟨Ω, mΩ, P, ξ, hP, hξ⟩ := StationaryProof.exists_regular l (zero_lt_one.trans_le hl)
  let := mΩ
  let := hP
  let μ (v : ℝ) : Measure Height := if hv : 0 ≤ v then
      (stationaryLaw η d v l hd.1 hv hdl hlt).exists.choose else 0
  have hμ (v : ℝ) (hv : 0 ≤ v) : IsStationaryLaw η d v l (μ v) := by
    rw [show μ v = _ from dite_eq_left hv]
    exact (stationaryLaw η d v l hd.1 hv hdl hlt).exists.choose_spec
  have hpos : ∀ᶠ v in 𝓝[>] (0 : ℝ), 0 < v := self_mem_nhdsWithin
  have hμev : ∀ᶠ v in 𝓝[>] (0 : ℝ), IsStationaryLaw η d v l (μ v) :=
    hpos.mono fun v hv => hμ v hv.le
  let κ (v t : ℝ) (y : Plane) := stationaryMeanCovariance η d v (μ v) P ξ t 1 0 y
  let u := referenceCoupling η d
  obtain ⟨hu, hupos⟩ := fixed_cutoff_coupling η hd
  have hEv (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (y : Plane) :
      ∃ C : ℝ, ∀ᶠ v in 𝓝[>] (0 : ℝ),
        |κ v t y - expansionPolynomial k (u v) (fun j => A j (t, y))| ≤ C * u v ^ (k + 1) := by
    obtain ⟨C, hC⟩ := hLocal t ht y
    refine ⟨C, ?_⟩
    have hlog := (hu.mul_const (Real.log (1 + torusNorm l y))).eventually
      (by rw [zero_mul]; exact Iic_mem_nhds zero_lt_one)
    filter_upwards [fixed_cutoff_weak η hd hu₀, hμev, hlog] with v hv hμv hvlog
    exact hC Ω P ξ hξ v hv (μ v) hμv hvlog
  constructor
  · intro t ht y
    obtain ⟨C, hC⟩ := hEv t ht y
    have h₁ := coefficient_limit hk (fun j => A j (t, y)) hu hupos hC
    have hx : Tendsto (fun v => κ v t y / u v) (𝓝[>] 0) (𝓝 (A 1 (t, y))) := by
      simpa only [Finset.range_one, Finset.sum_singleton, pow_zero, one_mul, hA₀ t ht y, sub_zero, pow_one] using h₁
    exact tendsto_nhds_unique hx (smoothedCovarianceFirstOrder η Ω P l ξ hξ hl hlt
      d hd.1 hd.2 t ht y μ hμev)
  · let v (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
    let X (n : ℕ) (z : Icc (0 : ℝ) 1 × Plane) := κ (v n) z.1 z.2
    have hv (n : ℕ) : 0 < v n := by dsimp [v]; positivity
    have hXm (n : ℕ) : Measurable (X n) :=
      ((stationaryMeasurementIntegrals η Ω P l ξ hξ hl hlt d hd (v n) (hv n) (μ (v n))
        (hμ (v n) (hv n).le)).2.1 1 1 one_pos zero_le_one).1
    refine measurable_coefficients k (u ∘ v) X (fun j z => A j (z.1, z.2))
      (hu.comp tends_pos_sequence) (tends_pos_sequence.eventually hupos) hXm ?_
    intro z
    obtain ⟨C, hC⟩ := hEv z.1 z.1.property z.2
    exact ⟨C, tends_pos_sequence.eventually hC⟩

end KPZ.CovarianceExpansion
