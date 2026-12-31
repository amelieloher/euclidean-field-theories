module
-- FROZEN_ANCHOR_PREFIX_BEGIN

import KPZ.Proofs.Strong.Measurements.AllScales
public import KPZ.Statements.Strong.MeasurementsAllScales

/-!
# Corollary 1.3 of paper 2: the coupling at all scales

Source: `paper-strong/sections/01-introduction.tex:181-187`. The statement is `KPZ.Strong.AllScales.Stmt` of
`KPZ/Statements/Strong/MeasurementsAllScales.lean`, written out; the docstring there quotes the printed statement
and says how the Lean form departs from it. Frozen on 20 December 2026 with the authors' approval: a change of this
statement, or of a definition it uses, needs their approval.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.Strong

/-- **Corollary 1.3 of paper 2**: the coupling at all scales. -/
theorem allScales :
    ∀ (η : Mollifier) (V : ℝ), 0 < V → ∃ C : ℝ, 1 ≤ C ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace ⊤ → Ω → ℝ), IsWhiteNoise ⊤ ξ P →
    ∀ (l : ℝ≥0∞) (Ωl : Type) [MeasurableSpace Ωl] (Pl : Measure Ωl) [IsProbabilityMeasure Pl]
      (ξl : NoiseSpace l → Ωl → ℝ), IsRegularWhiteNoise l ξl Pl →
    ∀ (v ε R L : ℝ), 0 < v → v ≤ V → 0 < ε → ε ≤ R → l = ENNReal.ofReal (L / R) →
      let Rs := starRadius v ε
      (R ≤ Rs → C * R ≤ L) →
      (Rs ≤ R → C * Rs * Real.sqrt ((R / Rs) ^ 2 * size η v P ξ ((R / Rs) ^ 2)) ≤ L) →
      ∀ μ : Measure Height, IsStationaryLaw η (ε / R) v l μ →
      let g := Weak.measuredCoupling η (ε / R) v μ Pl ξl
      0 < g ∧ |g⁻¹ - max (1 / v - (2 * Real.pi)⁻¹ * Real.log (R / ε)) 0| ≤ C :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact KPZ.Strong.AllScales.proof
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZ.Strong
-- FROZEN_ANCHOR_SUFFIX_END
