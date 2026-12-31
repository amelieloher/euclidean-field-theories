module

public import KPZ.Defs.Measurements
public import KPZ.Defs.WeakExpansion

/-! Weak expansions and estimates of the scalar measurements. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace KPZ

/-- Proposition 6.11, Expansion of the
measurements. The spread, point variance divided by u, and noise divided by u have
expansions to every finite order with free coefficient one, in that order on Fin 3.
The noise-only observables have second moments at almost every initial height, and
the two conditional variance integrals carry the integrability used in the proof. -/
def ScalarMeasurementsExpansion.Stmt : Prop :=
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
          (observationTimeLaw.prod μ) ∧
        Integrable (fun z : ℝ × Height => condVariance η d v P ξ z.1 Ψ z.2)
          (observationTimeLaw.prod μ) ∧
        ∀ i : Fin 3, ExpansionError (fun x : ℝ => ‖x‖ₑ) k C u
          (![spread μ, pointVariance η d v μ P ξ / u, measuredNoise η d v μ P ξ / u] i)
          (A i d l)

/-- Proposition 6.13, Weak radii.
The spread differs from one by O(u), the variance and noise differ from u by O(u²),
and the reciprocal measured coupling has the two stated constant coefficients.
The positive coupling, used by Proposition 6.14, follows by shrinking the same u₀.
The period has its finite upper-domain condition explicit. -/
def WeakRadiusMeasurements.Stmt : Prop :=
  ∀ η : Mollifier, ∃ u₀ θ C₀ c₀ c₁ : ℝ, 0 < u₀ ∧ 0 < θ ∧ 0 ≤ C₀ ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (l : ℝ≥0∞) (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
      1 ≤ l → l < ⊤ → ∀ d v : ℝ, WeakCoupling η u₀ d v →
      ∀ μ : Measure Height, IsStationaryLaw η d v l μ →
      let u := referenceCoupling η d v
      let g := measuredCoupling η d v μ P ξ
      0 < g ∧ |spread μ - 1| ≤ C₀ * u ∧
      |pointVariance η d v μ P ξ - u| + |measuredNoise η d v μ P ξ - u| ≤ C₀ * u ^ 2 ∧
      |(2 * Real.pi * g)⁻¹ - u⁻¹ - c₀ - c₁ * u| ≤
        C₀ * (u ^ 2 + d ^ θ + l.toReal ^ (-θ))

end KPZ
