module
-- FROZEN_ANCHOR_PREFIX_BEGIN

import KPZ.Proofs.SHF.Tsai
public import KPZ.Statements.SHF.Tsai

/-!
# Theorem C(a) of paper 3, given Tsai's facts: the size of the fluctuations is a function of θ

Source: `paper-shf/sections/01-introduction.tex:191-219`. The statement is `KPZ.SHF.Tsai.sizeFunction.Stmt` of
`KPZ/Statements/SHF/Tsai.lean`, written out; the docstring there quotes the printed statement and says how the Lean
form departs from it. Frozen on 20 December 2026 with the authors' approval: a change of this statement, or of a
definition it uses, needs their approval.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace KPZ.SHF

/-- **Theorem C(a) of paper 3, given Tsai's facts**: the size of the fluctuations is a function of θ. -/
theorem tsai_sizeFunction :
    ∀ (η : Mollifier) (θ : ℝ), TsaiFacts θ →
    ∀ (Ω₁ Ω₂ : Type) [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
      (P₁ : Measure Ω₁) (P₂ : Measure Ω₂) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
      (Z₁ : Flow Ω₁) (Z₂ : Flow Ω₂),
      IsLimitPoint η θ P₁ Z₁ → IsLimitPoint η θ P₂ Z₂ →
      ∀ T : ℝ, flowSize P₁ Z₁ (unitLength η θ ^ 2) T = flowSize P₂ Z₂ (unitLength η θ ^ 2) T :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact KPZ.SHF.Tsai.sizeFunction.proof
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZ.SHF
-- FROZEN_ANCHOR_SUFFIX_END
