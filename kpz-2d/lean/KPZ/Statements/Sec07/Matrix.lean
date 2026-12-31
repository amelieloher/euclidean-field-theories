module

public import KPZ.Defs.MatrixMeasurements
public import KPZ.Defs.WeakExpansion

/-! Skew normalisation, entry expansions, and the directional weak-radius estimates. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace KPZ

/-- Lemma 6.12.
The diagonal energy divided by u, the directional variance divided by u, and the
sum of skew entries divided by u² have expansions of each order. The three
quantities are indexed in this order on Fin 3. Coefficients and limits are chosen
before v and the noise. -/
def MatrixEntriesExpansion.Stmt : Prop :=
  ∀ (η : Mollifier) (ψ : MatrixBump) (k : ℕ) (τ : ℝ), 0 < τ → τ ≤ 1 →
    ∃ u₀ θ C : ℝ, 0 < u₀ ∧ 0 < θ ∧ 0 < C ∧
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
          (![energyPairing η d v τ μ P ξ Φ₁ Φ₁ / u, variance Φ₁ μ / u,
            directionalSkew η ψ d v τ μ P ξ / u ^ 2] i) (A i d l)

/-- Uniform positive bounds and convergence for the skew normalisation at a fixed τ
(Lemma 7.4 and Proposition 7.5). The quantification over noises makes τ and the bounds
independent of the choice of realisation. -/
def HasUniformSkewNormalization (η : Mollifier) (ψ : MatrixBump) (τ c C : ℝ)
    (s : ℝ → ℝ≥0∞ → ℝ) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (l : ℝ≥0∞) (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
    1 ≤ l → l < ⊤ → ∀ d ∈ Set.Ioc (0 : ℝ) 1,
      IsSkewNormalization η ψ d τ P ξ (s d l) ∧ c * τ ≤ s d l ∧ s d l ≤ C * τ

/-- Lemma 7.4, A signed entry.
The right-hand limit defining s exists for every τ ∈ (0,1] and both cutoff
and period in the full domain. There is a common τ₀ for which the bounds cτ
and Cτ hold for every τ ∈ (0,τ₀]. -/
def DirectionalSkewLeadingCoefficient.Stmt : Prop :=
  ∀ (η : Mollifier) (ψ : MatrixBump), ∃ (τ₀ c C : ℝ) (s : ℝ → ℝ≥0∞ → ℝ → ℝ),
    0 < τ₀ ∧ τ₀ ≤ 1 ∧ 0 < c ∧ c ≤ C ∧
    (∀ τ ∈ Set.Ioc (0 : ℝ) τ₀, HasUniformSkewNormalization η ψ τ c C (fun d l => s d l τ)) ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (l : ℝ≥0∞) (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
      1 ≤ l → l < ⊤ → ∀ d ∈ Set.Ioc (0 : ℝ) 1, ∀ τ ∈ Set.Ioc (0 : ℝ) 1,
        IsSkewNormalization η ψ d τ P ξ (s d l τ)

/-- Proposition 7.5, Matrix measurements at weak radii.
The given τ and bounds express “τ = τ₀ as in Lemma 7.4”; any τ with these bounds
works in the proof. The rate is given by its unique positive solution property.
The estimates apply to that solution, with positivity of the coupling and variance
included by the paper's small-threshold choice. The three constants in the inverse
expansion are uniform in cutoff and period. -/
def WeakDirectionalMeasurements.Stmt : Prop :=
  ∀ (η : Mollifier) (ψ : MatrixBump) (τ c C : ℝ) (s : ℝ → ℝ≥0∞ → ℝ), 0 < τ → τ ≤ 1 → 0 < c → c ≤ C →
    HasUniformSkewNormalization η ψ τ c C s →
    ∃ u₀ θ C₀ c₀ c₁ : ℝ, 0 < u₀ ∧ 0 < θ ∧ 0 ≤ C₀ ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (l : ℝ≥0∞) (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
      1 ≤ l → l < ⊤ → ∀ d v : ℝ, WeakCoupling η u₀ d v →
        ∀ μ : Measure Height, IsStationaryLaw η d v l μ →
        let u := referenceCoupling η d v
        0 < variance (directionalHeightTest η ψ d l 0) μ ∧
        (∃! N, IsDirectionalRate η ψ d v τ μ P ξ N) ∧
        ∀ N : ℝ, IsDirectionalRate η ψ d v τ μ P ξ N →
          let g := directionalCoupling η ψ d v τ μ P ξ (s d l) N
          0 < g ∧ |directionalNoise η ψ d v τ μ P ξ - u| ≤ C₀ * u ^ 2 ∧
          |N - 1| + |directionalNonlinearity η ψ d v τ μ P ξ (s d l) - 1| ≤ C₀ * u ∧
          |(2 * Real.pi * g)⁻¹ - u⁻¹ - c₀ - c₁ * u| ≤
            C₀ * (u ^ 2 + d ^ θ + l.toReal ^ (-θ))

end KPZ
