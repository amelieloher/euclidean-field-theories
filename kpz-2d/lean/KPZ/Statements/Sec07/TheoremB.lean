module

public import KPZ.Statements.Sec07.Matrix
public import KPZ.Defs.Growth

/-! # Theorem B -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace KPZ

/-- Theorem B, The energy matrix.
The skew normalisation is uniformly positive and bounded at the chosen τ.
The directional rate is the unique positive solution, and the measurements
and flow bound use it. The directional coupling is positive, so that the inverses in the flow
bound are those of the paper. The noise at each radius is an arbitrary regular white noise on the
common space; in the sum only the indices `i ≤ k ≤ j` carry a law, a noise and a rate. The input
bounds u_A, θ_A, C_A may be those of Theorem A: B chooses a smaller threshold
and exponent and a larger bound, exactly as in the deduction of Theorem B from Theorem A.
The law at each radius satisfies IsStationaryLaw; StationaryLaw supplies existence
and uniqueness. -/
def TheoremB.Stmt : Prop :=
  ∀ (η : Mollifier) (ψ : MatrixBump),
    ∃ (τ c C : ℝ) (s : ℝ → ℝ≥0∞ → ℝ),
      0 < τ ∧ τ ≤ 1 ∧ 0 < c ∧ c ≤ C ∧ HasUniformSkewNormalization η ψ τ c C s ∧
    ∀ a uA θA CA : ℝ, 1 < a → 0 < uA → 0 < θA → 0 ≤ CA →
    ∃ u₀ θ C₀ : ℝ, 0 < u₀ ∧ u₀ ≤ uA ∧ 0 < θ ∧ θ ≤ θA ∧ CA ≤ C₀ ∧
    ∀ uStar : ℝ, 0 < uStar → uStar ≤ u₀ →
    ∃ v₀ : ℝ, 0 < v₀ ∧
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

end KPZ
