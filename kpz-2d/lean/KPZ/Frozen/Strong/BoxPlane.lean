module
-- FROZEN_ANCHOR_PREFIX_BEGIN

import KPZ.Proofs.Strong.BoxPlane
public import KPZ.Statements.Strong.BoxPlane

/-!
# Corollary 7.3 of paper 2: all ends at once, on the plane

Source: `paper-strong/sections/07-measurements.tex:189-195`. The statement is `KPZ.Strong.BoxPlane.Stmt` of
`KPZ/Statements/Strong/BoxPlane.lean`, written out; the docstring there quotes the printed statement and says how
the Lean form departs from it. Frozen on 20 December 2026 with the authors' approval: a change of this statement, or
of a definition it uses, needs their approval.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.Strong

/-- **Corollary 7.3 of paper 2**: all ends at once, on the plane. -/
theorem boxPlane :
    ∀ (η : Mollifier) (V : ℝ), 0 < V →
    ∀ (α p : ℝ), 0 < α → 1 ≤ p → ∃ C : ℝ, 0 < C ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace ⊤ → Ω → ℝ), IsWhiteNoise ⊤ ξ P →
    ∀ v : ℝ, 0 < v → v ≤ V → ∀ t : ℝ, 2 ≤ t →
      let r := growthRadius η (starCutoff v) v P ξ t
      let X := fun ω => ⨆ x : Plane, ⨆ y : Plane, ENNReal.ofReal
        (|twoEndedHeight η (starCutoff v) v ξ 0 t (r • x) (r • y) ω -
            velocity η (starCutoff v) v P ξ * t| / (1 + ‖x‖ + ‖y‖) ^ α)
      MemLp X (ENNReal.ofReal p) P ∧
        eLpNorm X (ENNReal.ofReal p) P ≤ ENNReal.ofReal (C * size η v P ξ t) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact KPZ.Strong.BoxPlane.proof
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZ.Strong
-- FROZEN_ANCHOR_SUFFIX_END
