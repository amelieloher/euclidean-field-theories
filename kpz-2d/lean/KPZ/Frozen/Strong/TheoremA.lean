module
-- FROZEN_ANCHOR_PREFIX_BEGIN

import KPZ.Proofs.Strong.TheoremA
public import KPZ.Statements.Strong.TheoremA

/-!
# Theorem A of paper 2: growth of the fluctuations

Source: `paper-strong/sections/01-introduction.tex:118-123`. The statement is `KPZ.Strong.TheoremA.Stmt` of
`KPZ/Statements/Strong/TheoremA.lean`, written out; the docstring there quotes the printed statement and says how
the Lean form departs from it. Frozen on 20 December 2026 with the authors' approval: a change of this statement, or
of a definition it uses, needs their approval.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace KPZ.Strong

/-- **Theorem A of paper 2**: growth of the fluctuations. -/
theorem theoremA :
    ∀ η : Mollifier, ∀ V : ℝ, 0 < V →
      ∃ δ C : ℝ, 0 < δ ∧ δ < 1 / 4 ∧ 1 ≤ C ∧
        ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (ξ : NoiseSpace ⊤ → Ω → ℝ), IsWhiteNoise ⊤ ξ P →
        ∀ v : ℝ, 0 < v → v ≤ V →
        ∀ S T : ℝ, 1 ≤ S → S ≤ T →
          C⁻¹ * (T / S) ^ δ ≤ size η v P ξ T / size η v P ξ S ∧
          size η v P ξ T / size η v P ξ S ≤ C * (T / S) ^ (1 / 2 - δ) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact KPZ.Strong.TheoremA.proof
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZ.Strong
-- FROZEN_ANCHOR_SUFFIX_END
