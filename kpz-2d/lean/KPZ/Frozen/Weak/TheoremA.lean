module
-- FROZEN_ANCHOR_PREFIX_BEGIN

import KPZ.Proofs.Weak.TheoremA
public import KPZ.Statements.Weak.TheoremA

/-!
# Theorem A of paper 1: the flow at weak coupling

Source: `paper-weak/sections/01-introduction.tex:142-155`. The statement is `KPZ.Weak.TheoremA.Stmt` of
`KPZ/Statements/Weak/TheoremA.lean`, written out; the docstring there quotes the printed statement and says how the
Lean form departs from it. Frozen on 20 December 2026 with the authors' approval: a change of this statement, or of
a definition it uses, needs their approval.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace KPZ.Weak

/-- **Theorem A of paper 1**: the flow at weak coupling. -/
theorem theoremA :
    ∀ η : Mollifier, ∃ uStar θ C : ℝ, 0 < uStar ∧ uStar < 1 ∧ 0 < θ ∧ θ < 1 ∧ 0 ≤ C ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (v ε R L : ℝ), 0 < v → 0 < ε → ε ≤ R → R ≤ L →
        0 < runningCoupling η v ε R → runningCoupling η v ε R ≤ uStar →
        (∀ μ : Measure Height, IsStationaryLaw η (ε / R) v (ENNReal.ofReal (L / R)) μ →
          ∀ ξ : NoiseSpace (ENNReal.ofReal (L / R)) → Ω → ℝ,
            IsRegularWhiteNoise (ENNReal.ofReal (L / R)) ξ P →
            let u := runningCoupling η v ε R
            let g := measuredCoupling η (ε / R) v μ P ξ
            0 < g ∧
            |spread μ - 1| ≤ C * u ∧
            |pointVariance η (ε / R) v μ P ξ - u| ≤ C * u ^ 2 ∧
            |measuredNoise η (ε / R) v μ P ξ - u| ≤ C * u ^ 2 ∧
            |g⁻¹ - (v⁻¹ - (2 * Real.pi)⁻¹ * Real.log (R / ε))| ≤ C) ∧
        ∀ i j : ℕ, i < j →
          let Rk := fun k : ℕ => ε * 2 ^ k
          Rk j ≤ R →
          ∀ μ : ℕ → Measure Height,
            (∀ k ∈ Finset.Icc i j,
              IsStationaryLaw η (ε / Rk k) v (ENNReal.ofReal (L / Rk k)) (μ k)) →
          ∀ ξ : (k : ℕ) → NoiseSpace (ENNReal.ofReal (L / Rk k)) → Ω → ℝ,
            (∀ k ∈ Finset.Icc i j, IsRegularWhiteNoise (ENNReal.ofReal (L / Rk k)) (ξ k) P) →
            let g := fun k => measuredCoupling η (ε / Rk k) v (μ k) P (ξ k)
            (∑ k ∈ Finset.Ico i j, |(g (k + 1))⁻¹ - (g k)⁻¹ + Real.log 2 / (2 * Real.pi)|) ≤
              C * (g j + (ε / Rk i) ^ θ + (Rk j / L) ^ θ) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact KPZ.Weak.TheoremA.proof
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZ.Weak
-- FROZEN_ANCHOR_SUFFIX_END
