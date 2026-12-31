module

public import KPZ.Defs.Observation.DynamicWeak
public import KPZ.Defs.WeakExpansion
public import KPZ.Statements.Sec05.Basic

/-!
# Paper 1, Section 7: the dynamic measurements at radius one

Lemma 6.15 (`l.matrix.expansion`), Lemma 7.4 (`l.skew`) and Proposition 7.5 (`p.matrix`) of
paper 1, for the objects of `KPZ.Defs.Observation.DynamicWeak` (the tests X_i, Y of (3.4), the
mean square change, the asymmetry 𝒜 of (3.7), the ratio 𝓡, and Q̃, Ñ, Λ, g̃ of (3.6), (3.8)).

Lean form, common to the three statements.
* Radius one: d = ε ∈ (0, 1] is the cutoff and l = L ∈ [1, ∞) the side of the torus. The constants
  depend on the mollifier η (ρ = η ⋆ η): `∀ η ∃ constants`.
* "For v > 0 and 0 < u ≤ u⋆" is `KPZ.WeakCoupling η u⋆ d v` (as in Theorem 6.1 and Prop 6.16 of
  paper 1 in this repository); the measurements are those of every stationary law μ
  (`KPZ.IsStationaryLaw`) and every regular white noise ξ on a common probability space (Ω, P).
* s(ε, L) is a function s of (d, l), given with the property that it is the limit of 𝒜/v² as
  v → 0 (`KPZ.Weak.IsAsymmetryLimit`), for every noise.

The weak range "`u ≤ u⋆`" is encoded as `KPZ.WeakCoupling η u⋆ d v` with
`u = referenceCoupling η d v`, the disk-problem value; paper 1's `u_R` of (e.u) is the same number
in the weak range, and the printed hypothesis implies `KPZ.WeakCoupling` once `u⋆ ≤ v₁`
(`KPZ.Weak.weakCoupling_of_runningCoupling`, the bridge Theorems A and B of paper 1 use).
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.Weak

/-- **Lemma 6.15 of paper 1** (`paper-weak/sections/06-expansion.tex:646-652`, `l.matrix.expansion`).
For every k ≥ 0 and τ ∈ (0, 1] there are u⋆, θ > 0 and C, depending only on k, τ and ρ, such that
each of E[(X_1(H_τ) − X_1(H_0))²]/u, Var[X_1(H_0)]/u and 𝒜/u² has an expansion of order k with
constant C and rate θ (Definition 6.6). The coefficients A depend on (ε, L) only, and B are their
limits; this is the form of `KPZ.MatrixEntriesExpansion.Stmt` (the combined paper, Lemma 6.12). -/
def MatrixExpansion.Stmt : Prop :=
  ∀ (η : Mollifier) (k : ℕ) (τ : ℝ), 0 < τ → τ ≤ 1 →
    ∃ u₀ θ C : ℝ, 0 < u₀ ∧ 0 < θ ∧ 0 < C ∧
    ∃ (A : Fin 3 → ℝ → ℝ≥0∞ → ℕ → ℝ) (B : Fin 3 → ℕ → ℝ),
      (∀ i, ∀ d ∈ Set.Ioc (0 : ℝ) 1, ∀ l : ℝ≥0∞, 1 ≤ l → l < ⊤ →
        ExpansionCoefficients (fun x => ‖x‖ₑ) k C θ d l.toReal (A i d l) (B i)) ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (l : ℝ≥0∞) (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
        1 ≤ l → l < ⊤ → ∀ d v : ℝ, WeakCoupling η u₀ d v →
        ∀ μ : Measure Height, IsStationaryLaw η d v l μ →
        let u := referenceCoupling η d v
        ∀ i : Fin 3, ExpansionError (fun x : ℝ => ‖x‖ₑ) k C u
          (![meanSquareChange η d v τ μ P ξ (slopeTest η d l 0) / u,
            variance (slopeTest η d l 0) μ / u,
            asymmetry η d v τ μ P ξ / u ^ 2] i) (A i d l)

/-- s(ε, L) is the limit of 𝒜/v² at the time τ and lies in [c, C], for all ε ≤ 1 ≤ L and every
noise. -/
def HasUniformAsymmetryLimit (η : Mollifier) (τ c C : ℝ) (s : ℝ → ℝ≥0∞ → ℝ) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (l : ℝ≥0∞) (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
    1 ≤ l → l < ⊤ → ∀ d ∈ Set.Ioc (0 : ℝ) 1,
      IsAsymmetryLimit η d τ P ξ (s d l) ∧ c ≤ s d l ∧ s d l ≤ C

/-- **Lemma 7.4 of paper 1** (`paper-weak/sections/07-dynamics.tex:340-342`, `l.skew`). For every
τ ∈ (0, 1], 0 < ε ≤ 1 and L ≥ 1 the limit s(ε, L) = lim_{v→0} 𝒜/v² exists. There are τ ∈ (0, 1]
and 0 < c ≤ C, depending only on ρ, with c ≤ s(ε, L) ≤ C for all ε ≤ 1 ≤ L.

Lean form: "the limit exists" is the existence of a number s(d, l), independent of the noise, with
`IsAsymmetryLimit` (the limit along every family of stationary laws, for every noise). -/
def SkewAtOneTime.Stmt : Prop :=
  ∀ η : Mollifier,
    (∀ τ ∈ Set.Ioc (0 : ℝ) 1, ∃ s : ℝ → ℝ≥0∞ → ℝ,
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (l : ℝ≥0∞) (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
        1 ≤ l → l < ⊤ → ∀ d ∈ Set.Ioc (0 : ℝ) 1, IsAsymmetryLimit η d τ P ξ (s d l)) ∧
    ∃ τ ∈ Set.Ioc (0 : ℝ) 1, ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∃ s : ℝ → ℝ≥0∞ → ℝ, HasUniformAsymmetryLimit η τ c C s

/-- **Proposition 7.5 of paper 1** (`paper-weak/sections/07-dynamics.tex:488-497`, `p.matrix`).
There are u⋆, θ > 0, C < ∞ and c̃₀, c̃₁, depending only on ρ, such that for ε ≤ 1 ≤ L, v > 0 and
0 < u ≤ u⋆ the equation 𝓡(N) = E[(X_1(H_τ) − X_1(H_0))²]/Var[X_1(H_0)] has exactly one solution
N = Ñ > 0, and |Q̃ − u| ≤ Cu², |Ñ − 1| + |Λ − 1| ≤ Cu,
|1/g̃ − 1/u − c̃₀ − c̃₁u| ≤ C(u² + ε^θ + L^{−θ}).

Lean form.
* The paper fixes τ as the time of Lemma 7.4. Here τ ∈ (0, 1] is any time at which s satisfies the
  conclusion of Lemma 7.4 (`HasUniformAsymmetryLimit η τ c C s`); the constants depend on ρ, τ, c
  and C. With the τ, c, C, s of Lemma 7.4 this is the printed statement.
* Added conclusions: Var[X_1(H_0)] > 0 and g̃ > 0 (they are divided by). -/
def DynamicMeasurements.Stmt : Prop :=
  ∀ (η : Mollifier) (τ c C : ℝ) (s : ℝ → ℝ≥0∞ → ℝ),
    0 < τ → τ ≤ 1 → 0 < c → c ≤ C → HasUniformAsymmetryLimit η τ c C s →
    ∃ u₀ θ C₀ c₀ c₁ : ℝ, 0 < u₀ ∧ 0 < θ ∧ 0 ≤ C₀ ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (l : ℝ≥0∞) (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
      1 ≤ l → l < ⊤ → ∀ d v : ℝ, WeakCoupling η u₀ d v →
        ∀ μ : Measure Height, IsStationaryLaw η d v l μ →
        let u := referenceCoupling η d v
        0 < variance (slopeTest η d l 0) μ ∧
        (∃! N, IsDynamicRate η d v τ μ P ξ N) ∧
        ∀ N : ℝ, IsDynamicRate η d v τ μ P ξ N →
          let g := dynamicCoupling η d v τ μ P ξ (s d l) N
          0 < g ∧ |dynamicNoise η d v τ μ P ξ - u| ≤ C₀ * u ^ 2 ∧
          |N - 1| + |dynamicNonlinearity η d v τ μ P ξ (s d l) - 1| ≤ C₀ * u ∧
          |g⁻¹ - u⁻¹ - c₀ - c₁ * u| ≤ C₀ * (u ^ 2 + d ^ θ + l.toReal ^ (-θ))

end KPZ.Weak
