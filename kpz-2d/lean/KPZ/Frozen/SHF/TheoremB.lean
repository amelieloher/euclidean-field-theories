module
-- FROZEN_ANCHOR_PREFIX_BEGIN

import KPZ.Proofs.SHF.Main.TheoremB
public import KPZ.Statements.SHF.Coupling

/-!
# Theorem B of paper 3: weak and strong coupling

Source: `paper-shf/sections/01-introduction.tex:137-163`. The statement is `KPZ.SHF.TheoremB.Stmt` of
`KPZ/Statements/SHF/Coupling.lean`, written out; the docstring there quotes the printed statement and says how the
Lean form departs from it. Frozen on 20 December 2026 with the authors' approval: a change of this statement, or of
a definition it uses, needs their approval.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace KPZ.SHF

/-- **Theorem B of paper 3**: weak and strong coupling. -/
theorem theoremB :
    ∀ η : Mollifier, ∃ uStar c₀ c₁ C : ℝ, 0 < uStar ∧ 0 < C ∧
    ∀ (θ : ℝ) (S : TwoFutureSequence η (unitLength η θ)) (φ : ℕ → ℕ), StrictMono φ →
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ν1 ν2 : ℝ≥0 → Ω → Measure Plane) (Z1 Z2 : Flow Ω) Ψ,
      TwoFutureConclusions η θ S φ P ν1 ν2 Z1 Z2 Ψ →
      let Rbar := scatteringLength θ
      let u : ℝ → ℝ := runningCoupling θ
      let Re := Rbar * Real.exp (-(2 * Real.pi / uStar))
      let T : ℝ → ℝ≥0 := fun R => (R ^ 2).toNNReal
      let N : ℝ → ℝ := fun R => limitSpread P (ν1 0) R
      let V : ℝ → ℝ := fun R => limitVariance P (ν1 (T R)) (ν2 (T R)) R
      let Q : ℝ → ℝ := fun R => limitNoise P (ν1 (T R)) (ν2 (T R)) R
      let g : ℝ → ℝ := fun R => limitCoupling P (ν1 0) (ν1 (T R)) (ν2 (T R)) R
      -- (i)
      (∀ R : ℝ, 0 < R →
        limitSpreadENN P (ν1 0) R < ⊤ ∧
        (∀ y : Plane, Integrable (fun ω => (measureHeight (R ^ 2) (ν1 (T R) ω) 0 -
            measureHeight (R ^ 2) (ν2 (T R) ω) 0) * (measureHeight (R ^ 2) (ν1 (T R) ω) y -
            measureHeight (R ^ 2) (ν2 (T R) ω) y)) P) ∧
        Integrable (fun y => futureCovariance P (ν1 (T R)) (ν2 (T R)) (R ^ 2) y) ∧
        1 ≤ N R ∧ 0 < g R ∧
        MeasurementsConverge S.toStationarySequence φ P ν1 ν2 R) ∧
      -- (ii)
      (∀ R : ℝ, 0 < R → R ≤ Re →
        |N R - 1| ≤ C * u R ∧ |V R - u R| + |Q R - u R| ≤ C * u R ^ 2 ∧
        |1 / g R - 1 / u R - c₀ - c₁ * u R| ≤ C * u R ^ 2) ∧
      (∀ (R₀ : ℝ) (i j : ℤ), 0 < R₀ → i < j → (2 : ℝ) ^ j * R₀ ≤ Re →
        ∑ n ∈ Finset.Ico i j,
            |1 / g ((2 : ℝ) ^ (n + 1) * R₀) - 1 / g ((2 : ℝ) ^ n * R₀) + Real.log 2 / (2 * Real.pi)|
          ≤ C * g ((2 : ℝ) ^ j * R₀)) ∧
      -- (iii)
      (∀ R : ℝ, Re ≤ R →
        let A := flowSize P Z1 (unitLength η θ ^ 2) (R ^ 2)
        C⁻¹ ≤ N R / A ∧ N R / A ≤ C ∧ C⁻¹ ≤ V R / A ^ 2 ∧ V R / A ^ 2 ≤ C ∧
        C⁻¹ ≤ Q R / A ^ 3 ∧ Q R / A ^ 3 ≤ C ∧ C⁻¹ ≤ g R ∧ g R ≤ C) ∧
      -- (iv)
      ∀ R : ℝ, 0 < R → |1 / g R - max ((2 * Real.pi)⁻¹ * Real.log (Rbar / R)) 0| ≤ C :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact KPZ.SHF.TheoremB.proof
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZ.SHF
-- FROZEN_ANCHOR_SUFFIX_END
