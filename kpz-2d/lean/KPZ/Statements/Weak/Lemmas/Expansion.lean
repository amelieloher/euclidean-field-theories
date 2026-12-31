module

public import KPZ.Statements.Sec06.ObservationExpansion
public import KPZ.Statements.Sec06.Functions
public import KPZ.Statements.Sec06.Covariance

/-!
# Paper 1, Section 6: products of densities, functions of integrals, the covariance

Proposition 6.6 and Lemmas 6.11, 6.12 and 6.13 of paper 1 (`paper-weak/sections/06-expansion.tex`).
Each is an instance of a statement of the original paper in the Lean: Proposition 6.6 of Theorem 6.4
(`KPZ.ObservationExpansion.Stmt`) for observations made only of positions drawn from
`m_s(H_0)`, `s = 1 + T`; Lemma 6.11 of Lemma 6.8 (`KPZ.SampledFunctionExpansion.Stmt`) without
positions; Lemmas 6.12 and 6.13 of Lemmas 6.9 and 6.10 (`KPZ.SmoothedCovarianceFirstOrder.Stmt`,
`KPZ.SmoothedCovarianceExpansion.Stmt`) at the one time `t = 1`.

Encoding, as in the Lean for the original paper: units of `R` (`R = 1`), so `ε ≤ 1 ≤ L` is `0 < d ≤ 1`,
`1 ≤ l < ⊤`; "`u ≤ u⋆`" is `KPZ.WeakCoupling η u⋆ d v`; statements hold for every stationary law
`μ` (`KPZ.IsStationaryLaw`) and every regular white noise `ξ`. Expansions (paper-1 Definition 6.2,
`06-expansion.tex:59-67`) are `KPZ.ExpansionError` and `KPZ.ExpansionCoefficients`; observations
(paper-1 Definition 6.8, `06-expansion.tex:383-393`) are `KPZ.IsObservation` for an
`KPZ.ObservationShape`.

The weak range "`u ≤ u⋆`" is encoded as `KPZ.WeakCoupling η u⋆ d v` with
`u = referenceCoupling η d v`, the disk-problem value; paper 1's `u_R` of (e.u) is the same number
in the weak range, and the printed hypothesis implies `KPZ.WeakCoupling` once `u⋆ ≤ v₁`
(`KPZ.Weak.weakCoupling_of_runningCoupling`, the bridge Theorems A and B of paper 1 use).
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace KPZ.Weak

/-- The shape of the observation `E[m_{1+T}(H_0)^{⊗ℓ}]`: `ℓ` positions drawn from the density at
smoothing time `1 + T` of the initial height, and no powers of the height changes
(paper-1 Definition 6.8 with all `m^{(a)} = m_{1+T}(H_0)` and `r₁ = r₂ = 0`). -/
def densityShape (ℓ : ℕ) : ObservationShape := ⟨ℓ, 0, 0, 0, 0, 0⟩

/-- The law `p_s(x) dx` of the heat kernel at time `s` on the plane. -/
def heatLaw (s : ℝ) : Measure Plane := volume.withDensity fun x => ENNReal.ofReal (heatKernel s x)

/-- **Proposition 6.6 of paper 1** (`p.densities`, `paper-weak/sections/06-expansion.tex:312-319`),
"Products of densities".

"For all integers `k, n ≥ 0` there are `u⋆, θ > 0` and `C`, depending only on `k`, `n` and `ρ`,
such that for `1 ≤ s ≤ 2` and `ℓ ≤ n` the law `E[m_s^{⊗ℓ}]` has the following properties.
(i) It has an expansion of order `k` with constant `C` and rate `θ`, and its coefficient of order
zero is `p_s^{⊗ℓ}`. (ii) Each coefficient `𝒳_j` and its limit satisfy
`∫ e^{|y|²/C} d|𝒳_j|(y) ≤ C`, where `|y| = max_a |y_a|`. (iii) Let `f_1, …, f_ℓ` be tests of one
position bounded by one. If more than `2j` of them are centred for `p_s`, on `𝕋_L`, then
`∫ f_1 ⊗ ⋯ ⊗ f_ℓ d𝒳_j = 0`. The same holds for the limit, with centring on `ℝ²`."

Lean form. The law `E[m_s^{⊗ℓ}]` is the observation (`KPZ.IsObservation`) at time `T = s - 1` of
shape `densityShape ℓ`, whose sample is `∫ f d m_{1+T}(H_0)^{⊗ℓ}`. The coefficients are
`A d l s j` (on the torus, as measures on the representatives) and their limits `B s j`; the
three clauses for the torus (`l < ⊤`) and for the plane (`l = ⊤`, the limit) are stated together
through `μ := if l = ⊤ then B s else A d l s`, as in `KPZ.ObservationExpansion.Stmt`. "More than
`2j` centred tests" is: a set `J` of centred tests with `2j < #J`. -/
def ProductsOfDensities.Stmt : Prop :=
  ∀ (η : Mollifier) (k n : ℕ), ∃ uStar θ C : ℝ, 0 < uStar ∧ 0 < θ ∧ 0 < C ∧
    ∀ ℓ : ℕ, ℓ ≤ n →
    ∃ (A : ℝ → ℝ≥0∞ → ℝ → ℕ → SignedMeasure (Fin ℓ → Plane))
      (B : ℝ → ℕ → SignedMeasure (Fin ℓ → Plane)),
    (∀ s ∈ Set.Icc (1 : ℝ) 2, ∀ l : ℝ≥0∞, 1 ≤ l → ∀ d : ℝ, 0 < d → d ≤ 1 →
      let μ := if l = ⊤ then B s else A d l s
      (∀ j ≤ k,
        (∫⁻ X, ENNReal.ofReal (Real.exp ((⨆ i : Fin ℓ, torusNorm l (X i)) ^ 2 / C))
          ∂(μ j).totalVariation) ≤ ENNReal.ofReal C) ∧
      (∀ f : (Fin ℓ → Plane) → ℝ, Measurable f → IsPeriodicTest l f → (∀ X, |f X| ≤ 1) →
        integrateSigned (μ 0) f =
          ∫ X, f X ∂(Measure.pi fun _ : Fin ℓ => heatLaw s).map (projectPositions l)) ∧
      (∀ j ≤ k, ∀ f : Fin ℓ → Plane → ℝ,
        (∀ i, Measurable (f i) ∧ IsPeriodic l (f i) ∧ ∀ x, |f i x| ≤ 1) →
        ∀ J : Finset (Fin ℓ), (∀ i ∈ J, ∫ x, f i x ∂heatLaw s = 0) → 2 * j < J.card →
        integrateSigned (μ j) (fun X => ∏ i, f i (X i)) = 0)) ∧
    (∀ s ∈ Set.Icc (1 : ℝ) 2, ∀ d : ℝ, 0 < d → d ≤ 1 → ∀ l : ℝ≥0∞, 1 ≤ l → l < ⊤ →
      (∀ j ≤ k, IsProjectedMeasure l (A d l s j)) ∧
      ExpansionCoefficients (weightedVariation 1) k C θ d l.toReal
        (A d l s) (fun j => (B s j).map (projectPositions l))) ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (l : ℝ≥0∞) (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
      1 ≤ l → l < ⊤ → ∀ d v : ℝ, WeakCoupling η uStar d v →
      ∀ μ : Measure Height, IsStationaryLaw η d v l μ →
      ∀ s ∈ Set.Icc (1 : ℝ) 2, ∃ ν : SignedMeasure (Fin ℓ → Plane),
        IsObservation η d v μ P ξ (s - 1) (densityShape ℓ) ν ∧
        ExpansionError (weightedVariation 1) k C (referenceCoupling η d v) ν (A d l s)

/-- **Lemma 6.11 of paper 1** (`l.functions`, `paper-weak/sections/06-expansion.tex:488-497`),
"Functions of integrals against the densities".

"For all integers `k ≥ 0` and `n ≥ 1` there are `u⋆ > 0` and `C`, depending only on `k`, `n` and
`ρ`, with the following property. Let `0 ≤ T ≤ 1`, `U ≥ 1` and `r₁ + r₂ ≤ n`, and let `𝒴¹, 𝒴²`
be as in Definition 6.8. For `1 ≤ b ≤ n` let `Z_b = ∫ f_b dm^{(b)}`, where `m^{(b)}` is one of the
four densities of Definition 6.8 and `f_b` is a test with `0 ≤ f_b ≤ U` and free mean one,
`∫ f_b dp^{(b)} = 1`. Let `Υ` be a measurable function on `ℝⁿ` with `E[Υ(Z)⁴] ≤ U⁴`, and let `Υ_k`
be a polynomial of degree at most `2k + 1` with coefficients bounded by `U`, such that
`|Υ(z) - Υ_k(z)| ≤ U max_b |z_b - 1|^{2k+2}` if `max_b |z_b - 1| ≤ 1/2`. Then
`|E[(Υ(Z) - Υ_k(Z)) (𝒴¹)^{r₁} (𝒴²)^{r₂}]| ≤ C U^C u^{k+1}`."

Lean form, as in `KPZ.SampledFunctionExpansion.Stmt` (Lemma 6.8 of the original paper, of which this is the case
without positions, `φ ≡ 1`): the sample is `z = (H_0, (ω¹, ω²))` under
`KPZ.observationInputLaw μ P`; `index b` selects the density `m^{(b)}` among the four of
`KPZ.observationMaximiser`; `𝒴^i = F_1(H^i_T, 0) - F_{1+T}(H_0, 0)`; `Υ_k` is an
`MvPolynomial`; `max_b |z_b - 1|` is the sup norm `‖z - 1‖`. The finite fourth moment is
`MemLp _ 4` with the bound on its integral. The statement is made for every `n` (print: `n ≥ 1`).
Added conclusion (not in print): the error is integrable. -/
def FunctionsOfIntegrals.Stmt : Prop :=
  ∀ (η : Mollifier) (k n : ℕ), ∃ uStar C : ℝ, 0 < uStar ∧ 0 < C ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (l : ℝ≥0∞) (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
    1 ≤ l → l < ⊤ → ∀ d v : ℝ, WeakCoupling η uStar d v →
    ∀ μ : Measure Height, IsStationaryLaw η d v l μ →
    ∀ T ∈ Set.Icc (0 : ℝ) 1, ∀ U : ℝ, 1 ≤ U → ∀ r₁ r₂ : ℕ, r₁ + r₂ ≤ n →
    ∀ index : Fin n → Fin 4, ∀ f : Fin n → Plane → ℝ,
      (∀ b, Measurable (f b) ∧ IsPeriodic l (f b) ∧
        (∀ x, f b x ∈ Set.Icc (0 : ℝ) U) ∧
        (∫ x, f b x ∂observationFreeLaw T (index b)) = 1) →
    ∀ (Υ : (Fin n → ℝ) → ℝ) (Q : MvPolynomial (Fin n) ℝ), Measurable Υ →
      let Pz := observationInputLaw μ P
      let Z := fun z b => ∫ x, f b x ∂observationMaximiser η d v ξ T z (index b)
      let Y₁ := fun z : Height × (Ω × Ω) =>
        smoothedHeight 1 (flow η d v ξ 0 T z.1 z.2.1) 0 - smoothedHeight (1 + T) z.1 0
      let Y₂ := fun z : Height × (Ω × Ω) =>
        smoothedHeight 1 (flow η d v ξ 0 T z.1 z.2.2) 0 - smoothedHeight (1 + T) z.1 0
      MemLp (fun z => Υ (Z z)) 4 Pz →
      (∫⁻ z, ‖Υ (Z z)‖ₑ ^ (4 : ℕ) ∂Pz) ≤ ENNReal.ofReal (U ^ (4 : ℕ)) →
      Q.totalDegree ≤ 2 * k + 1 → (∀ p, |Q.coeff p| ≤ U) →
      (∀ z, ‖z - 1‖ ≤ 1 / 2 → |Υ z - MvPolynomial.eval z Q| ≤ U * ‖z - 1‖ ^ (2 * k + 2)) →
      let err := fun z => (Υ (Z z) - MvPolynomial.eval (Z z) Q) * (Y₁ z ^ r₁ * Y₂ z ^ r₂)
      Integrable err Pz ∧ |∫ z, err z ∂Pz| ≤ C * U ^ C * referenceCoupling η d v ^ (k + 1)

/-- **Lemma 6.12 of paper 1** (`l.first`, `paper-weak/sections/06-expansion.tex:528-530`), "First
order": "Let `ε ≤ 1 ≤ L` and `y ∈ 𝕋_L` be fixed. Then `κ(y)/u → K_1(y)` as `v → 0`", where
(`06-expansion.tex:519-521`) `κ(y) = E[Cov(F_1(H_1, 0), F_1(H_1, y) | H_0)]` and
`K_1(y) = ∫_0^1 (ρ_ε * p_{2(1+r)})(y) dr`.

Lean form: `κ(y)` is `KPZ.stationaryMeanCovariance η d v μ P ξ 1 1 0 y` and `K_1` is
`KPZ.linearSmoothedCovariance η d l 1`; the stationary law depends on `v`, so it is a family
`μ v`, stationary for small `v > 0`; the limit is from `v > 0`. -/
def FirstOrder.Stmt : Prop :=
  ∀ (η : Mollifier) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (l : ℝ≥0∞) (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
    1 ≤ l → l < ⊤ → ∀ d : ℝ, 0 < d → d ≤ 1 → ∀ y : Plane,
      ∀ μ : ℝ → Measure Height,
        (∀ᶠ v in 𝓝[>] (0 : ℝ), IsStationaryLaw η d v l (μ v)) →
      Tendsto (fun v => stationaryMeanCovariance η d v (μ v) P ξ 1 1 0 y /
        referenceCoupling η d v) (𝓝[>] 0) (𝓝 (linearSmoothedCovariance η d l 1 y))

/-- **Lemma 6.13 of paper 1** (`l.kappa`, `paper-weak/sections/06-expansion.tex:550-556`), "The
covariance at one distance".

"For every integer `k ≥ 1` there are `u⋆, θ > 0` and `C`, depending only on `k` and `ρ`, and for
every `q > 0` a constant `C_q`, depending only on `k`, `q` and `ρ`, with the following property.
There are numbers `K_j(y) = K_j(y; ε, L)` for `2 ≤ j ≤ k` and `y ∈ 𝕋_L`, measurable in `y` and not
depending on `v`, such that, with `K_1` as above,
`|κ(y) - ∑_{j=1}^k u^j K_j(y)| ≤ C (1 + |y|)^C u^{k+1}` if `u ≤ u⋆` and `u log(2 + |y|) ≤ 1`,
and `|K_j(y)| ≤ C_q (1 + |y|)^{-q}`. There are numbers `K_j(y; 0, ∞)` for `y ∈ ℝ²` with
`|K_j(y; 0, ∞)| ≤ C_q (1 + |y|)^{-q}` and
`|K_j(y; ε, L) - K_j(y; 0, ∞)| ≤ C (1 + |y|)^C (ε^θ + L^{-θ})`."

Lean form: `K_j(y; ε, L)` is `K d l j y` for `1 ≤ j ≤ k`, with `K d l 1 = K_1`
(`KPZ.linearSmoothedCovariance η d l 1`), and `K_j(y; 0, ∞)` is `K' j y`; a point `y ∈ 𝕋_L` is any
lift `y : Plane`, `|y|` is `KPZ.torusNorm l y`, and the comparison with the plane is at the
representative `KPZ.torusRepresentative l y` in `[-L/2, L/2)²` (`06-expansion.tex:548`). The bounds
on `K_j` and `K'_j` are stated for `1 ≤ j ≤ k` (print: the numbers `K_j(y; 0, ∞)` are not indexed;
`K_1(y; 0, ∞)` is included here). -/
def CovarianceAtOneDistance.Stmt : Prop :=
  ∀ (η : Mollifier) (k : ℕ), 1 ≤ k → ∃ uStar θ C : ℝ, 0 < uStar ∧ 0 < θ ∧ 0 < C ∧
    ∃ (K : ℝ → ℝ≥0∞ → ℕ → Plane → ℝ) (K' : ℕ → Plane → ℝ),
      (∀ j, 1 ≤ j → j ≤ k → Measurable (K' j) ∧ ∀ d l, Measurable (K d l j)) ∧
      (∀ d : ℝ, 0 < d → d ≤ 1 → ∀ l : ℝ≥0∞, 1 ≤ l → l < ⊤ → ∀ y : Plane,
        K d l 1 y = linearSmoothedCovariance η d l 1 y ∧
        ∀ j, 1 ≤ j → j ≤ k →
          |K d l j y - K' j (torusRepresentative l y)| ≤
            C * (1 + torusNorm l y) ^ C * (d ^ θ + l.toReal ^ (-θ))) ∧
      (∀ q : ℝ, 0 < q → ∃ Cq : ℝ, 0 < Cq ∧
        ∀ j, 1 ≤ j → j ≤ k → ∀ y : Plane,
          |K' j y| ≤ Cq * (1 + ‖y‖) ^ (-q) ∧
          ∀ d : ℝ, 0 < d → d ≤ 1 → ∀ l : ℝ≥0∞, 1 ≤ l → l < ⊤ →
            |K d l j y| ≤ Cq * (1 + torusNorm l y) ^ (-q)) ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (l : ℝ≥0∞) (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
      1 ≤ l → l < ⊤ → ∀ d v : ℝ, WeakCoupling η uStar d v →
      ∀ μ : Measure Height, IsStationaryLaw η d v l μ → ∀ y : Plane,
        let u := referenceCoupling η d v
        u * Real.log (2 + torusNorm l y) ≤ 1 →
        |stationaryMeanCovariance η d v μ P ξ 1 1 0 y -
            ∑ j ∈ Finset.Icc 1 k, u ^ j * K d l j y| ≤
          C * (1 + torusNorm l y) ^ C * u ^ (k + 1)

end KPZ.Weak
