module

public import KPZ.Defs.Growth
public import KPZ.Defs.Measurements
public import KPZ.Statements.Sec07.Matrix

/-!
# Theorems A and B with the constants of the paper

`TheoremAi.Stmt`, `theoremA_ii`, `StrongCouplingMeasurements.Stmt` and `TheoremB.Stmt` state the
parts, each with constants of its
own. The paper chooses the constants once: Theorem A, "Fix `a > 1`. There are `u₀, θ > 0` and
`C₀ < ∞`, depending only on `a`
and `η`, such that for every `u⋆ ∈ (0, u₀]` there are `v₀ > 0`, `0 < δ ≤ c⋆ < 1/2` and
`C, K ∈ [1, ∞)`, depending also on `u⋆`, with the
following properties whenever `0 < v ≤ v₀` and `0 < ε ≤ L`"; Theorem B, "`u₀, θ, C₀` in Theorem A,
depending now
also on `ψ`, can be chosen such that".

The conclusions of the parts are repeated here word for word as predicates of the constants, with
one addition: the directional
coupling is positive, since its inverse occurs in the bound (proof of Theorem B). The two theorems
below choose the constants in the
order of the table of constants in the paper.

The measurements are Lean integrals and variances, which are `0` by convention where the integrand
is not integrable. This does not
happen here: the integrability is part of `SpreadEqSmoothedHeightDifference` (the spread),
`ScalarMeasurementsExpansion` (variance and
noise at weak radii), and `StationaryMeanCellVariance` and `StrongMeasurementsInUnits` (strong
radii);
`Foundations.GrowthObservable` gives the square integrability behind `A`. All of them are proved.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ

/-- The conclusion of Theorem A(i), "Weak radii", for given constants, with `ε ≤ R_e`. The
measurements at the radius `R` are those of every stationary law with cutoff `ε/R` on the torus of
side `L/R`, for every regular white noise there. The positivity of the coupling is stated because
its inverse occurs in the flow bound (3.1). -/
def WeakRadiiBounds (η : Mollifier) (a uStar v₀ θ C₀ : ℝ) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (v ε L : ℝ), 0 < v → v ≤ v₀ → 0 < ε → ε ≤ L →
    ε ≤ exitRadius η v uStar ε ∧
    (∀ R : ℝ, ε ≤ R → R ≤ min (exitRadius η v uStar ε) L →
      ∀ (μ : Measure Height), IsStationaryLaw η (ε/R) v (ENNReal.ofReal (L/R)) μ →
      ∀ ξ : NoiseSpace (ENNReal.ofReal (L / R)) → Ω → ℝ,
        IsRegularWhiteNoise (ENNReal.ofReal (L / R)) ξ P →
        let u := referenceCoupling η (ε/R) v
        0 < measuredCoupling η (ε/R) v μ P ξ ∧
        |spread μ - 1| ≤ C₀ * u ∧
        |pointVariance η (ε/R) v μ P ξ - u| + |measuredNoise η (ε/R) v μ P ξ - u| ≤
          C₀ * u ^ 2) ∧
    ∀ i j : ℕ, i < j →
      let R := fun k : ℕ => ε * a ^ k
      R j ≤ min (exitRadius η v uStar ε) L →
      ∀ μ : ℕ → Measure Height,
        (∀ k ∈ Finset.Icc i j, IsStationaryLaw η (ε/R k) v (ENNReal.ofReal (L/R k)) (μ k)) →
      ∀ ξ : (k : ℕ) → NoiseSpace (ENNReal.ofReal (L / R k)) → Ω → ℝ,
        (∀ k ∈ Finset.Icc i j, IsRegularWhiteNoise (ENNReal.ofReal (L / R k)) (ξ k) P) →
        let g := fun k => measuredCoupling η (ε / R k) v (μ k) P (ξ k)
        (∑ k ∈ Finset.Ico i j, |(g (k+1))⁻¹ - (g k)⁻¹ + Real.log a|) ≤
          C₀ * (g j + (ε / R i) ^ θ + (R j / L) ^ θ)

/-- The conclusion of Theorem A(ii), "Growth", for given constants. The size `A` is computed on the
plane, from any white noise there. -/
def GrowthBounds (η : Mollifier) (uStar v₀ δ cStar C : ℝ) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : NoiseSpace ⊤ → Ω → ℝ), IsWhiteNoise ⊤ ξ P →
  ∀ v : ℝ, 0 < v → v ≤ v₀ →
  ∀ S T : ℝ, 2 ≤ S → S ≤ T →
    C⁻¹ * (T / S) ^ δ ≤ growthSize η v uStar P ξ T / growthSize η v uStar P ξ S ∧
    growthSize η v uStar P ξ T / growthSize η v uStar P ξ S ≤ C * (T / S) ^ cStar

/-- The conclusion of Theorem A(iii), "Strong radii", and the last assertion of Theorem A, for given
constants. -/
def StrongRadiiBounds (η : Mollifier) (uStar v₀ C K : ℝ) : Prop :=
  ∀ (l : ℝ≥0∞), l < ⊤ →
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : NoiseSpace ⊤ → Ω → ℝ), IsWhiteNoise ⊤ ξ P →
  ∀ (Ωl : Type) [MeasurableSpace Ωl] (Pl : Measure Ωl) [IsProbabilityMeasure Pl]
    (ξl : NoiseSpace l → Ωl → ℝ), IsRegularWhiteNoise l ξl Pl →
  ∀ (v ε L R : ℝ), 0 < v → v ≤ v₀ → 0 < ε → ε ≤ L → 0 < R →
    l = ENNReal.ofReal (L / R) →
    let Re := exitRadius η v uStar ε
    let T := (R / Re) ^ 2
    let A := growthSize η v uStar P ξ (max T 2)
    let d := ε / R
    ∀ μ : Measure Height, IsStationaryLaw η d v l μ →
    let g := measuredCoupling η d v μ Pl ξl
    let err := |g⁻¹ - max (2 * Real.pi / v - Real.log (R / ε)) 0|
    (Re ≤ R → K * Re * Real.sqrt (T * A) ≤ L →
      spread μ / A ∈ Set.Icc C⁻¹ C ∧
      pointVariance η d v μ Pl ξl / A ^ 2 ∈ Set.Icc C⁻¹ C ∧
      measuredNoise η d v μ Pl ξl / A ^ 3 ∈ Set.Icc C⁻¹ C ∧
      g ∈ Set.Icc C⁻¹ C ∧ err ≤ C) ∧
    (ε ≤ R → R ≤ min Re L → err ≤ C)

/-- The conclusion of Theorem B at weak radii, for given constants, with the short time `τ` and the
normalisation `s = s_{d,l}` of the skew entry: the rate exists and is unique, the bounds on the
three coefficients hold, and (3.1) holds for the coupling that they define, which is positive. -/
def DirectionalRadiiBounds (η : Mollifier) (ψ : MatrixBump) (τ : ℝ) (s : ℝ → ℝ≥0∞ → ℝ)
    (a uStar v₀ θ C₀ : ℝ) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (v ε L : ℝ), 0 < v → v ≤ v₀ → 0 < ε → ε ≤ L →
    (∀ R : ℝ, ε ≤ R → R ≤ min (exitRadius η v uStar ε) L →
      ∀ (μ : Measure Height), IsStationaryLaw η (ε/R) v (ENNReal.ofReal (L/R)) μ →
      ∀ ξ : NoiseSpace (ENNReal.ofReal (L / R)) → Ω → ℝ,
        IsRegularWhiteNoise (ENNReal.ofReal (L / R)) ξ P →
        let u := referenceCoupling η (ε/R) v
        (∃! N, IsDirectionalRate η ψ (ε/R) v τ μ P ξ N) ∧
        ∀ N : ℝ, IsDirectionalRate η ψ (ε/R) v τ μ P ξ N →
          0 < directionalCoupling η ψ (ε/R) v τ μ P ξ (s (ε/R) (ENNReal.ofReal (L/R))) N ∧
          |directionalNoise η ψ (ε/R) v τ μ P ξ - u| ≤ C₀ * u ^ 2 ∧
          |N-1| + |directionalNonlinearity η ψ (ε/R) v τ μ P ξ
            (s (ε/R) (ENNReal.ofReal (L/R))) - 1| ≤ C₀ * u) ∧
    ∀ i j : ℕ, i < j →
      let R := fun k : ℕ => ε * a ^ k
      R j ≤ min (exitRadius η v uStar ε) L →
      ∀ μ : ℕ → Measure Height,
        (∀ k ∈ Finset.Icc i j, IsStationaryLaw η (ε/R k) v (ENNReal.ofReal (L/R k)) (μ k)) →
      ∀ ξ : (k : ℕ) → NoiseSpace (ENNReal.ofReal (L / R k)) → Ω → ℝ,
        (∀ k ∈ Finset.Icc i j, IsRegularWhiteNoise (ENNReal.ofReal (L / R k)) (ξ k) P) →
      ∀ N : ℕ → ℝ,
        (∀ k ∈ Finset.Icc i j, IsDirectionalRate η ψ (ε/R k) v τ (μ k) P (ξ k) (N k)) →
        let g := fun k => directionalCoupling η ψ (ε/R k) v τ (μ k) P (ξ k)
          (s (ε/R k) (ENNReal.ofReal (L/R k))) (N k)
        (∑ k ∈ Finset.Ico i j, |(g (k+1))⁻¹ - (g k)⁻¹ + Real.log a|) ≤
          C₀ * (g j + (ε / R i) ^ θ + (R j / L) ^ θ)

/-- **Theorem A**, with one choice of the constants for its three parts and the last assertion.
The numbers `v₀, δ, c⋆, K` are functions of `u⋆` that depend only on `η`, as in Table 2 (Section
4.7); their values matter only for `0 < u⋆ ≤ u₀`. `Foundations.StationaryLaw` gives existence and
uniqueness of the stationary law in the stated units. -/
def TheoremA.Stmt : Prop :=
  ∀ η : Mollifier, ∃ v₀ δ cStar K : ℝ → ℝ,
    ∀ a : ℝ, 1 < a →
    ∃ u₀ θ C₀ : ℝ, 0 < u₀ ∧ 0 < θ ∧ 0 ≤ C₀ ∧
    ∀ uStar : ℝ, 0 < uStar → uStar ≤ u₀ →
      0 < v₀ uStar ∧ 0 < δ uStar ∧ δ uStar ≤ cStar uStar ∧ cStar uStar < 1 / 2 ∧ 1 ≤ K uStar ∧
      ∃ C : ℝ, 1 ≤ C ∧
        WeakRadiiBounds η a uStar (v₀ uStar) θ C₀ ∧
        GrowthBounds η uStar (v₀ uStar) (δ uStar) (cStar uStar) C ∧
        StrongRadiiBounds η uStar (v₀ uStar) C (K uStar)

/-- **Theorem B**, with the constants of Theorem A: one choice of `u₀, θ, C₀`, depending also on
`ψ`, for the conclusions of both theorems. The time `τ` and the normalisation `s` depend only on `η`
and `ψ`; `v₀, δ, c⋆, K` are functions of `u⋆` that depend only on `η`, as in Theorem A.
`Foundations.StationaryLaw` gives existence and uniqueness of the stationary law in the stated
units. -/
def TheoremAB.Stmt : Prop :=
  ∀ η : Mollifier, ∃ v₀ δ cStar K : ℝ → ℝ,
    ∀ ψ : MatrixBump,
    ∃ (τ c C' : ℝ) (s : ℝ → ℝ≥0∞ → ℝ),
      0 < τ ∧ τ ≤ 1 ∧ 0 < c ∧ c ≤ C' ∧ HasUniformSkewNormalization η ψ τ c C' s ∧
    ∀ a : ℝ, 1 < a →
    ∃ u₀ θ C₀ : ℝ, 0 < u₀ ∧ 0 < θ ∧ 0 ≤ C₀ ∧
    ∀ uStar : ℝ, 0 < uStar → uStar ≤ u₀ →
      0 < v₀ uStar ∧ 0 < δ uStar ∧ δ uStar ≤ cStar uStar ∧ cStar uStar < 1 / 2 ∧ 1 ≤ K uStar ∧
      ∃ C : ℝ, 1 ≤ C ∧
        WeakRadiiBounds η a uStar (v₀ uStar) θ C₀ ∧
        GrowthBounds η uStar (v₀ uStar) (δ uStar) (cStar uStar) C ∧
        StrongRadiiBounds η uStar (v₀ uStar) C (K uStar) ∧
        DirectionalRadiiBounds η ψ τ s a uStar (v₀ uStar) θ C₀

end KPZ
