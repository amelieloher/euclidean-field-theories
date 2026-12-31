module
-- FROZEN_ANCHOR_PREFIX_BEGIN

import KPZ.Proofs.Strong.Velocity
public import KPZ.Statements.Strong.Velocity

/-!
# Corollary 5.22 of paper 2: the velocity

Source: `paper-strong/sections/05-lower.tex:841-843`. The statement is `KPZ.Strong.NegativeVelocity.Stmt` of
`KPZ/Statements/Strong/Velocity.lean`, written out; the docstring there quotes the printed statement and says how
the Lean form departs from it. Frozen on 20 December 2026 with the authors' approval: a change of this statement, or
of a definition it uses, needs their approval.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology

namespace KPZ.Strong

/-- **Corollary 5.22 of paper 2**: the velocity. -/
theorem negativeVelocity :
    ∀ η : Mollifier, ∀ V : ℝ, 0 < V →
      ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
        ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (ξ : NoiseSpace ⊤ → Ω → ℝ), IsWhiteNoise ⊤ ξ P →
        ∀ v : ℝ, 0 < v → v ≤ V →
          Tendsto (fun T => meanHeight η (starCutoff v) v P ξ T / T) atTop
            (𝓝 (velocity η (starCutoff v) v P ξ)) ∧
          -C ≤ velocity η (starCutoff v) v P ξ ∧ velocity η (starCutoff v) v P ξ ≤ -c :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact KPZ.Strong.NegativeVelocity.proof
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZ.Strong
-- FROZEN_ANCHOR_SUFFIX_END
