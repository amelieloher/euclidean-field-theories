module

public import KPZ.Statements.Weak.Dynamic
import KPZ.Proofs.Weak.Dynamic.Coupling
import KPZ.Proofs.Observation.Law
import KPZ.Proofs.Observation.Dynamic.Entries
import KPZ.Proofs.Observation.Dynamic.Measurements
import KPZ.Proofs.Observation.Dynamic.Skew
import KPZ.Proofs.Observation.Dynamic.SkewNumerical

/-!
# Paper 1: Lemma 6.15, Lemma 7.4 and Proposition 7.5

The instance ν = δ_τ, ψ = η_{1/4} of the general-law statements of
`KPZ.Statements.Weak.DynamicObservation`, through the identifications of
`KPZ.Proofs.Weak.Dynamic.Bridge` and `KPZ.Proofs.Weak.Dynamic.Coupling`.
* Lemma 6.15 from `KPZ.Observation.matrixEntriesExpansion`.
* Lemma 7.4: s(ε, L) is the spectral expression (7.6) at the lag τ
  (`KPZ.Observation.isSkewNormalization_spectral` at δ_τ), and for τ = τ₀ of
  `KPZ.Observation.DynamicProof.spectralSkewAt_bounds` it lies in [cτ₀, Cτ₀].
* Proposition 7.5 from `KPZ.Observation.weakDirectionalMeasurements`, with g̃ = 2π g^dir.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Weak

private theorem isObservationLaw_dirac_one {τ : ℝ} (hτ : 0 < τ) (hτ₁ : τ ≤ 1) :
    Observation.IsObservationLaw 1 (Measure.dirac τ) :=
  Observation.DynamicProof.IsObservationLaw.mono (Observation.isObservationLaw_dirac hτ) hτ₁

/-- **Lemma 6.15 of paper 1** (`paper-weak/sections/06-expansion.tex:646-652`). -/
public theorem matrixExpansion : MatrixExpansion.Stmt := by
  intro η k τ hτ hτ₁
  obtain ⟨u₀, θ, C, hu₀, hθ, hC, h⟩ := Observation.matrixEntriesExpansion η (testBump η) k
  obtain ⟨A, B, hA, hE⟩ := h (Measure.dirac τ) (isObservationLaw_dirac_one hτ hτ₁)
  refine ⟨u₀, θ, C, hu₀, hθ, hC, A, B, hA, ?_⟩
  intro Ω _ P _ l ξ hξ hl hlt d v hw μ hμ u i
  have hd : d ∈ Ioc (0 : ℝ) 1 := ⟨hw.d_pos, hw.d_le_one⟩
  have e := hE Ω P l ξ hξ hl hlt d v hw μ hμ i
  rw [meanSquareChange_slope_eq hd hw.v_pos.le hl hlt hξ hμ hτ,
    asymmetry_eq hd hw.v_pos.le hl hlt hξ hμ hτ.le, slopeTest_eq]
  exact e

/-- At δ_τ the spectral expression at the lag τ is the limit of 𝒜/v². -/
private theorem isAsymmetryLimit_spectral (η : Mollifier) {τ : ℝ} (hτ : 0 < τ) (hτ₁ : τ ≤ 1)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {l : ℝ≥0∞}
    {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsRegularWhiteNoise l ξ P) (hl : 1 ≤ l) (hlt : l < ⊤)
    {d : ℝ} (hd : d ∈ Ioc (0 : ℝ) 1) :
    IsAsymmetryLimit η d τ P ξ (Skew.spectralSkewAt η (testBump η) d l τ) := by
  have h := Observation.isSkewNormalization_spectral η (testBump η) hd hl hlt hξ
    (isObservationLaw_dirac_one hτ hτ₁)
  rw [integral_dirac] at h
  exact (isAsymmetryLimit_iff hd hl hlt hξ hτ.le _).mpr h

/-- **Lemma 7.4 of paper 1** (`paper-weak/sections/07-dynamics.tex:340-342`). -/
public theorem skewAtOneTime : SkewAtOneTime.Stmt := by
  intro η
  refine ⟨fun τ hτ => ⟨fun d l => Skew.spectralSkewAt η (testBump η) d l τ,
    fun Ω _ P _ l ξ hξ hl hlt d hd => isAsymmetryLimit_spectral η hτ.1 hτ.2 hξ hl hlt hd⟩, ?_⟩
  obtain ⟨τ₀, c, C, hτ₀, hτ₀₁, hc, hcC, hb⟩ :=
    Observation.DynamicProof.spectralSkewAt_bounds η (testBump η)
  refine ⟨τ₀, ⟨hτ₀, hτ₀₁⟩, c * τ₀, C * τ₀, mul_pos hc hτ₀,
    mul_le_mul_of_nonneg_right hcC hτ₀.le, fun d l => Skew.spectralSkewAt η (testBump η) d l τ₀,
    fun Ω _ P _ l ξ hξ hl hlt d hd => ?_⟩
  obtain ⟨h₁, h₂⟩ := hb τ₀ ⟨hτ₀, le_rfl⟩ d hd l hl hlt
  exact ⟨isAsymmetryLimit_spectral η hτ₀ hτ₀₁ hξ hl hlt hd, h₁, h₂⟩

/-- **Proposition 7.5 of paper 1** (`paper-weak/sections/07-dynamics.tex:488-497`). -/
public theorem dynamicMeasurements : DynamicMeasurements.Stmt := by
  intro η τ c C s hτ hτ₁ hc hcC hs
  have hS : Observation.HasUniformSkewNormalization (Measure.dirac τ) η (testBump η) c C s := by
    intro Ω _ P _ l ξ hξ hl hlt d hd
    obtain ⟨h₁, h₂, h₃⟩ := hs Ω P l ξ hξ hl hlt d hd
    exact ⟨(isAsymmetryLimit_iff hd hl hlt hξ hτ.le _).mp h₁, h₂, h₃⟩
  obtain ⟨u₀, θ, C₀, c₀, c₁, hu₀, hθ, hC₀, h⟩ :=
    Observation.weakDirectionalMeasurements η (testBump η) τ (Measure.dirac τ) c C s hτ hτ₁
      (Observation.isObservationLaw_dirac hτ) hc hcC hS
  refine ⟨u₀, θ, C₀, c₀, c₁, hu₀, hθ, hC₀, ?_⟩
  intro Ω _ P _ l ξ hξ hl hlt d v hw μ hμ u
  have hd : d ∈ Ioc (0 : ℝ) 1 := ⟨hw.d_pos, hw.d_le_one⟩
  have hv := hw.v_pos
  obtain ⟨hvar, hex, hall⟩ := h Ω P l ξ hξ hl hlt d v hw μ hμ
  have hiff := isDynamicRate_iff hd hv.le hl hlt hξ hμ hτ
  refine ⟨by rw [slopeTest_eq]; exact hvar, ?_, fun N hN => ?_⟩
  · obtain ⟨N, hN, huniq⟩ := hex
    exact ⟨N, (hiff N).mpr hN, fun N' hN' => huniq N' ((hiff N').mp hN')⟩
  · obtain ⟨hg, hQ, hNL, hcoup⟩ := hall N ((hiff N).mp hN)
    intro g
    have hgeq : g = 2 * Real.pi *
        Observation.directionalCoupling (Measure.dirac τ) η (testBump η) d v μ P ξ (s d l) N :=
      dynamicCoupling_eq hd hv hl hlt hξ hμ hτ (s d l) N
    rw [hgeq, dynamicNoise_eq hd hv hl hlt hξ hμ hτ, dynamicNonlinearity_eq hd hv hl hlt hξ hμ hτ]
    exact ⟨mul_pos (by positivity) hg, hQ, hNL, hcoup⟩

end KPZ.Weak
