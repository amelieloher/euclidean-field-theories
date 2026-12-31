module
-- FROZEN_ANCHOR_PREFIX_BEGIN

import KPZ.Proofs.SHF.TheoremE
public import KPZ.Statements.SHF.Polymer

/-!
# Theorem E(b)–(d) of paper 3: the continuum polymer

Source: `paper-shf/sections/01-introduction.tex:282-290`. The statement is `KPZ.SHF.TheoremE.Stmt` of
`KPZ/Statements/SHF/Polymer.lean`, written out; the docstring there quotes the printed statement and says how the
Lean form departs from it. Frozen on 20 December 2026 with the authors' approval: a change of this statement, or of
a definition it uses, needs their approval.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction

namespace KPZ.SHF

/-- **Theorem E(b)–(d) of paper 3**: the continuum polymer. -/
theorem theoremE :
    ∀ η : Mollifier, ∃ C c T₀ : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (θ : ℝ) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (Z : Flow Ω), IsLimitPoint η θ P Z →
    ∀ (T : ℝ) (h : unitLength η θ ^ 2 ≤ T - unitLength η θ ^ 2), 2 * unitLength η θ ^ 2 < T →
    ∀ Pol : Ω → ProbabilityMeasure (PathOn (unitLength η θ ^ 2) (T - unitLength η θ ^ 2)),
      IsPolymerOf P Z (unitLength η θ ^ 2) T h Pol →
      let r := flowRadius P Z (unitLength η θ ^ 2) T
      (∀ z : ℝ, 0 ≤ z →
        ∫⁻ ω, (Pol ω).toMeasure (strictExitEvent (z * r)) ∂P ≤
          ENNReal.ofReal (C * Real.exp (-c * z ^ 2))) ∧
      (T₀ * unitLength η θ ^ 2 ≤ T →
        ENNReal.ofReal c ≤ ∫⁻ ω, (Pol ω).toMeasure (exitEvent (c * r)) ∂P ∧
        ENNReal.ofReal (c / 2) ≤
          P {ω | ENNReal.ofReal (c / 2) ≤ (Pol ω).toMeasure (exitEvent (c * r))}) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact KPZ.SHF.TheoremE.proof
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZ.SHF
-- FROZEN_ANCHOR_SUFFIX_END
