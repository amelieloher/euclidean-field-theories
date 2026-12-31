module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Algebra.BigOperators.Intervals

/-! The algebraic summation of weak-radius step errors. -/

@[expose] public noncomputable section

open scoped BigOperators

namespace KPZ

/-- Proposition 6.14, with Remark 6.15.
Given a > 1, θ > 0, C₀ ≥ 0 and c₀, c₁, there are u₀ > 0 and C such that the reciprocal-coupling
expansion at each weak index implies the bound on the sum of absolute step errors.

We use the interval form of the remark: only i ≤ k ≤ j are used. The positive denominator
of (2.12) is b - k log(a)/(2π), with b = 1/𝔞(v) in the paper. Taking b as an arbitrary real
includes every application. The radius is ε a^k, written locally below. The sum has indices
i ≤ k < j. Positivity of each denominator follows from positivity at j and a > 1. -/
def SumInverseCouplingStepErrors.Stmt : Prop :=
  ∀ a θ C₀ c₀ c₁ : ℝ, 1 < a → 0 < θ → 0 ≤ C₀ →
    ∃ u₀ C : ℝ, 0 < u₀ ∧ 0 < C ∧
      ∀ ε L b : ℝ, 0 < ε → ε ≤ L → ∀ g : ℕ → ℝ, ∀ i j : ℕ, i < j →
        let R := fun k : ℕ => ε * a ^ k
        let u := fun k : ℕ => (b - k * Real.log a / (2 * Real.pi))⁻¹
        0 < b - j * Real.log a / (2 * Real.pi) → u j ≤ u₀ → R j ≤ L →
        (∀ k ∈ Finset.Icc i j, 0 < g k ∧
          |(2 * Real.pi * g k)⁻¹ - (u k)⁻¹ - c₀ - c₁ * u k| ≤
            C₀ * (u k ^ 2 + a ^ (-(k : ℝ) * θ) + (R k / L) ^ θ)) →
        (∑ k ∈ Finset.Ico i j, |(g (k + 1))⁻¹ - (g k)⁻¹ + Real.log a|) ≤
          C * (g j + a ^ (-(i : ℝ) * θ) + (R j / L) ^ θ)

end KPZ
