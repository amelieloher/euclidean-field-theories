module
-- FROZEN_ANCHOR_PREFIX_BEGIN

import KPZ.Proofs.Strong.TheoremB
public import KPZ.Statements.Strong.TheoremB

/-!
# Theorem B of paper 2: the measurements at strong coupling

Source: `paper-strong/sections/01-introduction.tex:161-167`. The statement is `KPZ.Strong.TheoremB.Stmt` of
`KPZ/Statements/Strong/TheoremB.lean`, written out; the docstring there quotes the printed statement and says how
the Lean form departs from it. Frozen on 20 December 2026 with the authors' approval: a change of this statement, or
of a definition it uses, needs their approval.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.Strong

/-- **Theorem B of paper 2**: the measurements at strong coupling. -/
theorem theoremB :
    ∀ (η : Mollifier) (V : ℝ), 0 < V → ∃ C : ℝ, 1 ≤ C ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace ⊤ → Ω → ℝ), IsWhiteNoise ⊤ ξ P →
    ∀ (l : ℝ≥0∞) (Ωl : Type) [MeasurableSpace Ωl] (Pl : Measure Ωl) [IsProbabilityMeasure Pl]
      (ξl : NoiseSpace l → Ωl → ℝ), IsRegularWhiteNoise l ξl Pl →
    ∀ (v R L : ℝ), 0 < v → v ≤ V → 1 ≤ R → l = ENNReal.ofReal (L / R) →
      let A := size η v P ξ (R ^ 2)
      let d := starCutoff v / R
      C * Real.sqrt (R ^ 2 * A) ≤ L →
      ∀ μ : Measure Height, IsStationaryLaw η d v l μ →
      spread μ / A ∈ Set.Icc C⁻¹ C ∧
      Weak.pointVariance η d v μ Pl ξl / A ^ 2 ∈ Set.Icc C⁻¹ C ∧
      Weak.measuredNoise η d v μ Pl ξl / A ^ 3 ∈ Set.Icc C⁻¹ C ∧
      Weak.measuredCoupling η d v μ Pl ξl ∈ Set.Icc C⁻¹ C :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact KPZ.Strong.TheoremB.proof
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZ.Strong
-- FROZEN_ANCHOR_SUFFIX_END
