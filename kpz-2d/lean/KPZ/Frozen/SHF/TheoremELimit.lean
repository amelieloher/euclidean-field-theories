module
-- FROZEN_ANCHOR_PREFIX_BEGIN

import KPZ.Proofs.SHF.TheoremE
public import KPZ.Statements.SHF.Polymer

/-!
# Theorem E(a) of paper 3: the polymer measures converge

Source: `paper-shf/sections/01-introduction.tex:282-290`. The statement is `KPZ.SHF.TheoremE.partLimit.Stmt` of
`KPZ/Statements/SHF/Polymer.lean`, written out; the docstring there quotes the printed statement and says how the
Lean form departs from it. Frozen on 20 December 2026 with the authors' approval: a change of this statement, or of
a definition it uses, needs their approval.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction

namespace KPZ.SHF

/-- **Theorem E(a) of paper 3**: the polymer measures converge. -/
theorem theoremE_partLimit :
    ∀ (η : Mollifier) (v : ℕ → ℝ), (∀ k, 0 < v k) → Tendsto v atTop (𝓝 0) →
    ∀ (N : NoiseSequence) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (Z₀ : Flow Ω), IsRefLimitPoint η P Z₀ →
      FlowTendsto N.P (fun k => kernelFlow η (refCutoff (v k)) (v k) (N.ξ k)) P Z₀ →
    ∀ (T : ℝ) (h : (1 : ℝ) ≤ T - 1), 2 < T →
    ∀ Pol : Ω → ProbabilityMeasure (PathOn 1 (T - 1)), IsPolymerOf P Z₀ 1 T h Pol →
      letI : MeasurableSpace (ProbabilityMeasure (PathOn 1 (T - 1)) × ℝ) := borel _
      haveI : BorelSpace (ProbabilityMeasure (PathOn 1 (T - 1)) × ℝ) := ⟨rfl⟩
      TendstoInDistribution
        (fun k ω => (mollifiedPolymer η (v k) (N.ξ k) T ω,
          heatKernel T 0 * (twoEndedMass η (refCutoff (v k)) (v k) (N.ξ k) 0 T 0 0 ω).toReal))
        atTop (fun ω => (Pol ω, (flowKernel Z₀ 1 0 T 0 0 ω).toReal)) N.P P :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact KPZ.SHF.TheoremE.partLimit.proof
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZ.SHF
-- FROZEN_ANCHOR_SUFFIX_END
