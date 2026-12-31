module

public import KPZ.Defs.Observation.Measurements
public import KPZ.Defs.WeakExpansion
public import KPZ.Statements.Sec06.Measurements

/-!
# Propositions 6.11 and 6.13 of the combined paper at a general law of observation times

The statements `KPZ.ScalarMeasurementsExpansion.Stmt` and `KPZ.WeakRadiusMeasurements.Stmt` of
the combined paper (`paper/sections/06-expansion.tex:403-408`, `:470-476`) with the observation-time law β
replaced by a parameter ν (`ScalarMeasurementsExpansionAt ν`, `WeakRadiusMeasurementsAt ν`); the
bodies are otherwise those of the combined paper, word for word, so that the instance ν = β is the combined-paper
statement by `Iff.rfl` (`KPZ.Observation.scalarMeasurementsExpansionAt_beta_iff`,
`KPZ.Observation.weakRadiusMeasurementsAt_beta_iff`). The `.Stmt`s assert them for every law of
observation times in (0, 1] (`KPZ.Observation.IsObservationLaw 1 ν`). Papers 1 and 2 use ν = δ₁: Propositions
6.14 and 6.16 of paper 1 are `KPZ.Weak.MeasurementsExpansion.Stmt` and
`KPZ.Weak.SecondOrder.Stmt`. The statements here generalise them: at ν = δ₁ they agree with them
up to the form of the integrability clauses (integrated against ν here, at the time 1 there) and,
for 6.13/6.16, the factor 2π in the coupling.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace KPZ.Observation

/-- Proposition 6.11 of the combined paper for the law ν of observation times (it generalises Proposition
6.14 of paper 1, which is the case ν = δ₁ up to the form of the integrability clauses: here they
are integrated against ν, in `KPZ.Weak.MeasurementsExpansion.Stmt` they are at the time 1): the
spread, the point variance divided by u, and the noise divided by u have expansions to every
finite order with free coefficient one, and the integrability clauses of the combined paper hold with β
replaced by ν. -/
def ScalarMeasurementsExpansionAt (ν : Measure ℝ) : Prop :=
  ∀ (η : Mollifier) (k : ℕ), ∃ u₀ θ C : ℝ, 0 < u₀ ∧ 0 < θ ∧ 0 < C ∧
    ∃ (A : Fin 3 → ℝ → ℝ≥0∞ → ℕ → ℝ) (B : Fin 3 → ℕ → ℝ),
      (∀ i, B i 0 = 1 ∧ ∀ d ∈ Set.Ioc (0 : ℝ) 1, ∀ l : ℝ≥0∞, 1 ≤ l → l < ⊤ →
        A i d l 0 = 1 ∧ ExpansionCoefficients (fun x => ‖x‖ₑ) k C θ d l.toReal
          (A i d l) (B i)) ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (l : ℝ≥0∞) (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
        1 ≤ l → l < ⊤ → ∀ d v : ℝ, WeakCoupling η u₀ d v →
        ∀ μ : Measure Height, IsStationaryLaw η d v l μ →
      let u := referenceCoupling η d v
        let Φ := fun h : Height => smoothedHeight 1 h 0
        let Ψ := fun h : Height => cellMean l (smoothedHeight 1 h)
        (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ᵐ h ∂μ,
          MemLp (fun ω => Φ (flow η d v ξ 0 t h ω)) 2 P ∧
          MemLp (fun ω => Ψ (flow η d v ξ 0 t h ω)) 2 P) ∧
        Integrable (fun z : ℝ × Height => condVariance η d v P ξ z.1 Φ z.2)
          (ν.prod μ) ∧
        Integrable (fun z : ℝ × Height => condVariance η d v P ξ z.1 Ψ z.2)
          (ν.prod μ) ∧
        ∀ i : Fin 3, ExpansionError (fun x : ℝ => ‖x‖ₑ) k C u
          (![spread μ, pointVariance ν η d v μ P ξ / u, measuredNoise ν η d v μ P ξ / u] i)
          (A i d l)

/-- Proposition 6.13 of the combined paper for the law ν of observation times (it generalises Proposition
6.16 of paper 1, which is the case ν = δ₁ up to the factor 2π in the coupling and the form of
the integrability clauses; see `KPZ.Weak.SecondOrder.Stmt`). -/
def WeakRadiusMeasurementsAt (ν : Measure ℝ) : Prop :=
  ∀ η : Mollifier, ∃ u₀ θ C₀ c₀ c₁ : ℝ, 0 < u₀ ∧ 0 < θ ∧ 0 ≤ C₀ ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (l : ℝ≥0∞) (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
      1 ≤ l → l < ⊤ → ∀ d v : ℝ, WeakCoupling η u₀ d v →
      ∀ μ : Measure Height, IsStationaryLaw η d v l μ →
      let u := referenceCoupling η d v
      let g := measuredCoupling ν η d v μ P ξ
      0 < g ∧ |spread μ - 1| ≤ C₀ * u ∧
      |pointVariance ν η d v μ P ξ - u| + |measuredNoise ν η d v μ P ξ - u| ≤ C₀ * u ^ 2 ∧
      |(2 * Real.pi * g)⁻¹ - u⁻¹ - c₀ - c₁ * u| ≤
        C₀ * (u ^ 2 + d ^ θ + l.toReal ^ (-θ))

/-- Proposition 6.11 of the combined paper (Proposition 6.14 of paper 1) for every law ν of observation
times in (0, 1]; the constants depend on ν. -/
def ScalarMeasurementsExpansion.Stmt : Prop :=
  ∀ ν : Measure ℝ, IsObservationLaw 1 ν → ScalarMeasurementsExpansionAt ν

/-- Proposition 6.13 of the combined paper (Proposition 6.16 of paper 1, coupling normalised with 2π) for
every law ν of observation times in (0, 1]; the constants depend on ν. -/
def WeakRadiusMeasurements.Stmt : Prop :=
  ∀ ν : Measure ℝ, IsObservationLaw 1 ν → WeakRadiusMeasurementsAt ν

end KPZ.Observation
