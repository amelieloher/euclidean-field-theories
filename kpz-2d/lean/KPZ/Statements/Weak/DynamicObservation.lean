module

public import KPZ.Defs.Observation.Dynamic
public import KPZ.Defs.Observation.Measurements
public import KPZ.Defs.WeakExpansion

/-!
# The dynamic measurements at a general observation-time law: Lemma 6.12, Lemma 7.4, Prop 7.5

The statements `KPZ.MatrixEntriesExpansion.Stmt`, `KPZ.DirectionalSkewLeadingCoefficient.Stmt`
and `KPZ.WeakDirectionalMeasurements.Stmt` (`KPZ/Statements/Sec07/Matrix.lean`) with the law β_τ of
observation times replaced by an arbitrary law ν (`KPZ.Observation.IsObservationLaw`). Paper 1
uses ν = δ_τ (`KPZ.Statements.Weak.Dynamic`).

Departures from the forms in the original paper:
* Lemma 6.12 holds for every law ν on (0, 1]; its constants u₀, θ, C are chosen before ν.
* Lemma 7.4 is split. The existence of the limit s holds for every law ν on (0, 1]
  (`SkewNormalizationExists.Stmt`). The positive bounds are a property of the law; for the combined paper
  (ν = β_τ) they are `KPZ.DirectionalSkewLeadingCoefficient.Stmt`, for paper 1 (ν = δ_τ)
  `KPZ.Weak.SkewAtOneTime.Stmt`.
* Prop 7.5 assumes bounds c ≤ s ≤ C on the normalisation at the fixed law (the combined paper writes them
  cτ ≤ s ≤ Cτ at the fixed τ; this is the same hypothesis with other constants).
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace KPZ.Observation

/-- Draft-4 Lemma 6.12 (paper 1 Lemma 6.15) at a law ν of observation times in (0, 1]. The
diagonal energy divided by u, the directional variance divided by u, and the skew entry divided by
u² have expansions of each order k, with u₀, θ, C chosen before ν and the coefficients before v
and the noise. -/
def MatrixEntriesExpansion.Stmt : Prop :=
  ∀ (η : Mollifier) (ψ : MatrixBump) (k : ℕ),
    ∃ u₀ θ C : ℝ, 0 < u₀ ∧ 0 < θ ∧ 0 < C ∧
    ∀ ν : Measure ℝ, IsObservationLaw 1 ν →
    ∃ (A : Fin 3 → ℝ → ℝ≥0∞ → ℕ → ℝ) (B : Fin 3 → ℕ → ℝ),
      (∀ i, ∀ d ∈ Set.Ioc (0 : ℝ) 1, ∀ l : ℝ≥0∞, 1 ≤ l → l < ⊤ →
        ExpansionCoefficients (fun x => ‖x‖ₑ) k C θ d l.toReal (A i d l) (B i)) ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (l : ℝ≥0∞) (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
        1 ≤ l → l < ⊤ → ∀ d v : ℝ, WeakCoupling η u₀ d v →
        ∀ μ : Measure Height, IsStationaryLaw η d v l μ →
        let u := referenceCoupling η d v
        let Φ₁ := directionalHeightTest η ψ d l 0
        ∀ i : Fin 3, ExpansionError (fun x : ℝ => ‖x‖ₑ) k C u
          (![energyPairing ν η d v μ P ξ Φ₁ Φ₁ / u, variance Φ₁ μ / u,
            directionalSkew ν η ψ d v μ P ξ / u ^ 2] i) (A i d l)

/-- Positive bounds and convergence for the skew normalisation at a fixed law ν, uniform in the
cutoff, the period and the noise (the hypothesis of Prop 7.5). -/
def HasUniformSkewNormalization (ν : Measure ℝ) (η : Mollifier) (ψ : MatrixBump) (c C : ℝ)
    (s : ℝ → ℝ≥0∞ → ℝ) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (l : ℝ≥0∞) (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
    1 ≤ l → l < ⊤ → ∀ d ∈ Set.Ioc (0 : ℝ) 1,
      IsSkewNormalization ν η ψ d P ξ (s d l) ∧ c ≤ s d l ∧ s d l ≤ C

/-- Draft-4 Lemma 7.4, first part, at a law ν of observation times in (0, 1]: the right-hand limit
s of the skew entry divided by v² exists, for every cutoff and period, and does not depend on the
noise. -/
def SkewNormalizationExists.Stmt : Prop :=
  ∀ (η : Mollifier) (ψ : MatrixBump) (ν : Measure ℝ), IsObservationLaw 1 ν →
    ∃ s : ℝ → ℝ≥0∞ → ℝ,
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (l : ℝ≥0∞) (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
      1 ≤ l → l < ⊤ → ∀ d ∈ Set.Ioc (0 : ℝ) 1, IsSkewNormalization ν η ψ d P ξ (s d l)

/-- Draft-4 Prop 7.5 (paper 1 Prop 7.5 with the factor 2π) at a law ν of observation times in
(0, τ], τ ≤ 1, given positive bounds on the skew normalisation. -/
def WeakDirectionalMeasurements.Stmt : Prop :=
  ∀ (η : Mollifier) (ψ : MatrixBump) (τ : ℝ) (ν : Measure ℝ) (c C : ℝ) (s : ℝ → ℝ≥0∞ → ℝ),
    0 < τ → τ ≤ 1 → IsObservationLaw τ ν → 0 < c → c ≤ C →
    HasUniformSkewNormalization ν η ψ c C s →
    ∃ u₀ θ C₀ c₀ c₁ : ℝ, 0 < u₀ ∧ 0 < θ ∧ 0 ≤ C₀ ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (l : ℝ≥0∞) (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
      1 ≤ l → l < ⊤ → ∀ d v : ℝ, WeakCoupling η u₀ d v →
        ∀ μ : Measure Height, IsStationaryLaw η d v l μ →
        let u := referenceCoupling η d v
        0 < variance (directionalHeightTest η ψ d l 0) μ ∧
        (∃! N, IsDirectionalRate ν η ψ d v μ P ξ N) ∧
        ∀ N : ℝ, IsDirectionalRate ν η ψ d v μ P ξ N →
          let g := directionalCoupling ν η ψ d v μ P ξ (s d l) N
          0 < g ∧ |directionalNoise ν η ψ d v μ P ξ - u| ≤ C₀ * u ^ 2 ∧
          |N - 1| + |directionalNonlinearity ν η ψ d v μ P ξ (s d l) - 1| ≤ C₀ * u ∧
          |(2 * Real.pi * g)⁻¹ - u⁻¹ - c₀ - c₁ * u| ≤
            C₀ * (u ^ 2 + d ^ θ + l.toReal ^ (-θ))

end KPZ.Observation
