module

public import KPZ.Statements.Sec07.Matrix
import KPZ.Proofs.Sec07.Skew.WeakStrength
import KPZ.Proofs.Closed.FoundationsStationarySolution

/-! Lemma 7.4, the signed entry. -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace KPZ

open Skew Foundations

private theorem spectral_normalization (η : Mollifier) (ψ : MatrixBump)
    {d : ℝ} (hd : d ∈ Ioc (0 : ℝ) 1) {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsRegularWhiteNoise l ξ P) {τ : ℝ} (hτ : 0 ≤ τ) :
    IsSkewNormalization η ψ d τ P ξ (spectralSkewNormalization η ψ d l τ) := by
  obtain ⟨B, _, hB⟩ := directionalSkew_rescaled_error η ψ hd hl hlt
  intro μ hμ
  have hdl : ENNReal.ofReal d ≤ l := (ENNReal.ofReal_le_one.2 hd.2).trans hl
  have hpos : ∀ᶠ v in 𝓝[>] (0 : ℝ), 0 < v := self_mem_nhdsWithin
  have hsmall : ∀ᶠ v : ℝ in 𝓝[>] 0, v ≤ 1 :=
    eventually_nhdsWithin_of_eventually_nhds (Iic_mem_nhds zero_lt_one)
  have he : ∀ᶠ v in 𝓝[>] (0 : ℝ),
      ‖directionalSkew η ψ d v τ (μ v) P ξ / v^2 - spectralSkewNormalization η ψ d l τ‖ ≤
        B * Real.sqrt v := by
    filter_upwards [hμ, hpos, hsmall] with v hμv hv hv₁
    obtain ⟨H, hH⟩ := (stationarySolution η d v l hd.1 hv.le hdl hlt Ω P ξ hξ).1
    exact hB Ω P ξ hξ v hv hv₁ (μ v) hμv H hH τ hτ
  have hlim : Tendsto (fun v => B * Real.sqrt v) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc : Continuous (fun v : ℝ => B * Real.sqrt v) := continuous_const.mul Real.continuous_sqrt
    have ht := (hc.continuousAt (x := (0 : ℝ))).mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
    simpa only [Real.sqrt_zero, mul_zero] using ht
  exact tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) he hlim)

/-- The signed directional entry has a common small-strength limit with
uniform positive short-time bounds. -/
public theorem directionalSkewLeadingCoefficient : DirectionalSkewLeadingCoefficient.Stmt := by
  intro η ψ
  obtain ⟨τ₀, c, C, hτ₀, hτ₁, hc, hcC, hbounds⟩ := spectralSkewNormalization_bounds η ψ
  refine ⟨τ₀, c, C, spectralSkewNormalization η ψ, hτ₀, hτ₁, hc, hcC, ?_, ?_⟩
  · intro τ hτ Ω _ P _ l ξ hξ hl hlt d hd
    exact ⟨spectral_normalization η ψ hd hl hlt hξ hτ.1.le, hbounds τ hτ d hd l hl hlt⟩
  · intro Ω _ P _ l ξ hξ hl hlt d hd τ hτ
    exact spectral_normalization η ψ hd hl hlt hξ hτ.1.le

end KPZ
