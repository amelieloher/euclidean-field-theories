module

public import KPZ.Defs.Measurements
public import KPZ.Defs.Growth

/-! # Theorem A(i) -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace KPZ

/-- Theorem A(i), in units d = ε/R, l = L/R.
The common constants u₀, θ, C₀ precede u⋆, and v₀ comes after u⋆. The constants for
the strong-radius and growth conclusions do not enter this part. We quantify over
each torus noise at a single radius and each family of torus noises on the finite
index interval, so the statement imposes no coupling of noises across radii.
The law at each radius satisfies IsStationaryLaw; StationaryLaw supplies existence
and uniqueness. Every white noise has a regular version with the same measurements, so nothing
is lost by taking a regular noise. The positivity of the coupling is stated because its inverse
appears below. -/
def TheoremAi.Stmt : Prop :=
  ∀ (η : Mollifier) (a : ℝ), 1 < a →
    ∃ u₀ θ C₀ : ℝ, 0 < u₀ ∧ 0 < θ ∧ 0 ≤ C₀ ∧
    ∀ uStar : ℝ, 0 < uStar → uStar ≤ u₀ →
    ∃ v₀ : ℝ, 0 < v₀ ∧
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

end KPZ
