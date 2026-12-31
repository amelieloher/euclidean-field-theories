module
-- FROZEN_ANCHOR_PREFIX_BEGIN

import KPZ.Proofs.SHF.Main.TheoremA
public import KPZ.Statements.SHF.Stationary

/-!
# Theorem A of paper 3: a stationary measure

Source: `paper-shf/sections/01-introduction.tex:90-102`. The statement is `KPZ.SHF.TheoremA.Stmt` of
`KPZ/Statements/SHF/Stationary.lean`, written out; the docstring there quotes the printed statement and says how the
Lean form departs from it. Frozen on 20 December 2026 with the authors' approval: a change of this statement, or of
a definition it uses, needs their approval.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal CompactlySupported

namespace KPZ.SHF

/-- **Theorem A of paper 3**: a stationary measure. -/
theorem theoremA :
    ∀ (η : Mollifier) (θ : ℝ) (S : StationarySequence η (unitLength η θ)),
      S.Tight ∧
      ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
        ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
          (ν : ℝ≥0 → Ω → Measure Plane) (Z : Flow Ω)
          (Ψ : ℝ≥0 → Measure Plane × (FlowTest → ℝ) → Measure Plane),
          StationaryConclusions η θ S (φ ∘ ψ) P ν Z Ψ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact KPZ.SHF.TheoremA.proof
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZ.SHF
-- FROZEN_ANCHOR_SUFFIX_END
