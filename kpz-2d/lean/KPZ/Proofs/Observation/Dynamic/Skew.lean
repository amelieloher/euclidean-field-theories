module

public import KPZ.Statements.Weak.DynamicObservation
public import KPZ.Proofs.Sec07.Skew.NumericalNormalization
import KPZ.Proofs.Observation.Law
import KPZ.Proofs.Observation.Dynamic.SkewStrength
import KPZ.Proofs.Observation.Dynamic.SkewNumerical
import KPZ.Proofs.Closed.FoundationsStationarySolution

/-!
# Lemma 7.4 of the original paper, first part, at a general law of observation times

Adapted from `KPZ/Proofs/Sec07/Skew.lean` (original paper, law β_τ). For a law ν on [0, 1] the skew
entry divided by v² tends, as v → 0, to the ν-average of the single-time Fourier expression
`KPZ.Skew.spectralSkewAt` (Steps 1 to 3 of the proof of Lemma 7.4).
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace KPZ.Observation

open Skew Foundations DynamicProof

/-- At a law ν on [0, 1], the skew normalisation is the ν-average of the single-time Fourier
expression. -/
public theorem isSkewNormalization_spectral (η : Mollifier) (ψ : MatrixBump)
    {d : ℝ} (hd : d ∈ Ioc (0 : ℝ) 1) {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsRegularWhiteNoise l ξ P) {ν : Measure ℝ}
    (hν : IsObservationLaw 1 ν) :
    IsSkewNormalization ν η ψ d P ξ (∫ t, spectralSkewAt η ψ d l t ∂ν) := by
  let : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  have hν₀ : ∀ᵐ t ∂ν, 0 ≤ t := hν.ae_mem_Icc.mono fun _ ht => ht.1
  have hTI := spectralSkewAt_integrable_of η ψ d hl hlt hν.ae_mem_Icc
  obtain ⟨B, _, hB⟩ := directionalSkew_rescaled_error_at η ψ hd hl hlt
  intro μ hμ
  have hdl : ENNReal.ofReal d ≤ l := (ENNReal.ofReal_le_one.2 hd.2).trans hl
  have hpos : ∀ᶠ v in 𝓝[>] (0 : ℝ), 0 < v := self_mem_nhdsWithin
  have hsmall : ∀ᶠ v : ℝ in 𝓝[>] 0, v ≤ 1 :=
    eventually_nhdsWithin_of_eventually_nhds (Iic_mem_nhds zero_lt_one)
  have he : ∀ᶠ v in 𝓝[>] (0 : ℝ),
      ‖directionalSkew ν η ψ d v (μ v) P ξ / v^2 - ∫ t, spectralSkewAt η ψ d l t ∂ν‖ ≤
        B * Real.sqrt v := by
    filter_upwards [hμ, hpos, hsmall] with v hμv hv hv₁
    obtain ⟨H, hH⟩ := (stationarySolution η d v l hd.1 hv.le hdl hlt Ω P ξ hξ).1
    exact hB Ω P ξ hξ v hv hv₁ (μ v) hμv H hH ν hν₀ hTI
  have hlim : Tendsto (fun v => B * Real.sqrt v) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc : Continuous (fun v : ℝ => B * Real.sqrt v) := continuous_const.mul Real.continuous_sqrt
    have ht := (hc.continuousAt (x := (0 : ℝ))).mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
    simpa only [Real.sqrt_zero, mul_zero] using ht
  exact tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) he hlim)

/-- Draft-4 Lemma 7.4, first part (paper 1 Lemma 7.4, first sentence), at every law ν on (0, 1]. -/
public theorem skewNormalizationExists : SkewNormalizationExists.Stmt := by
  intro η ψ ν hν
  exact ⟨fun d l => ∫ t, spectralSkewAt η ψ d l t ∂ν,
    fun Ω _ P _ l ξ hξ hl hlt d hd => isSkewNormalization_spectral η ψ hd hl hlt hξ hν⟩

end KPZ.Observation
