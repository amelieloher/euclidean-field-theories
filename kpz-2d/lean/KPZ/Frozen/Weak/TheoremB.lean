module
-- FROZEN_ANCHOR_PREFIX_BEGIN

import KPZ.Proofs.Weak.TheoremB
public import KPZ.Statements.Weak.TheoremB

/-!
# Theorem B of paper 1: the flow read from the dynamics

Source: `paper-weak/sections/03-results.tex:84-90`. The statement is `KPZ.Weak.TheoremB.Stmt` of
`KPZ/Statements/Weak/TheoremB.lean`, written out; the docstring there quotes the printed statement and says how the
Lean form departs from it. Frozen on 20 December 2026 with the authors' approval: a change of this statement, or of
a definition it uses, needs their approval.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace KPZ.Weak

/-- **Theorem B of paper 1**: the flow read from the dynamics. -/
theorem theoremB :
    ∀ η : Mollifier, ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧
      ∃ (s : ℝ → ℝ≥0∞ → ℝ) (c₁ C₁ : ℝ), 0 < c₁ ∧ c₁ ≤ C₁ ∧ HasUniformAsymmetryLimit η τ c₁ C₁ s ∧
      ∃ uStar θ C : ℝ, 0 < uStar ∧ uStar < 1 ∧ 0 < θ ∧ θ < 1 ∧ 0 ≤ C ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (v ε R L : ℝ), 0 < v → 0 < ε → ε ≤ R → R ≤ L →
        0 < runningCoupling η v ε R → runningCoupling η v ε R ≤ uStar →
        (∀ μ : Measure Height, IsStationaryLaw η (ε / R) v (ENNReal.ofReal (L / R)) μ →
          ∀ ξ : NoiseSpace (ENNReal.ofReal (L / R)) → Ω → ℝ,
            IsRegularWhiteNoise (ENNReal.ofReal (L / R)) ξ P →
            let u := runningCoupling η v ε R
            (∃! N, IsDynamicRate η (ε / R) v τ μ P ξ N) ∧
            ∀ N : ℝ, IsDynamicRate η (ε / R) v τ μ P ξ N →
              0 < dynamicCoupling η (ε / R) v τ μ P ξ (s (ε / R) (ENNReal.ofReal (L / R))) N ∧
              |dynamicNoise η (ε / R) v τ μ P ξ - u| ≤ C * u ^ 2 ∧
              |N - 1| ≤ C * u ∧
              |dynamicNonlinearity η (ε / R) v τ μ P ξ (s (ε / R) (ENNReal.ofReal (L / R))) - 1| ≤
                C * u) ∧
        ∀ i j : ℕ, i < j →
          let Rk := fun k : ℕ => ε * 2 ^ k
          Rk j ≤ R →
          ∀ μ : ℕ → Measure Height,
            (∀ k ∈ Finset.Icc i j,
              IsStationaryLaw η (ε / Rk k) v (ENNReal.ofReal (L / Rk k)) (μ k)) →
          ∀ ξ : (k : ℕ) → NoiseSpace (ENNReal.ofReal (L / Rk k)) → Ω → ℝ,
            (∀ k ∈ Finset.Icc i j, IsRegularWhiteNoise (ENNReal.ofReal (L / Rk k)) (ξ k) P) →
          ∀ N : ℕ → ℝ, (∀ k ∈ Finset.Icc i j, IsDynamicRate η (ε / Rk k) v τ (μ k) P (ξ k) (N k)) →
            let g := fun k => dynamicCoupling η (ε / Rk k) v τ (μ k) P (ξ k)
              (s (ε / Rk k) (ENNReal.ofReal (L / Rk k))) (N k)
            (∑ k ∈ Finset.Ico i j, |(g (k + 1))⁻¹ - (g k)⁻¹ + Real.log 2 / (2 * Real.pi)|) ≤
              C * (g j + (ε / Rk i) ^ θ + (Rk j / L) ^ θ) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact KPZ.Weak.TheoremB.proof
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZ.Weak
-- FROZEN_ANCHOR_SUFFIX_END
