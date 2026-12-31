module
-- FROZEN_ANCHOR_PREFIX_BEGIN

import KPZ.Proofs.SHF.Main.TheoremD
public import KPZ.Statements.SHF.Tsai

/-!
# Theorem D of paper 3, given Tsai's facts: γ₀ does not depend on the mollifier

Source: `paper-shf/sections/01-introduction.tex:232-249`. The statement is `KPZ.SHF.Tsai.mollifierIndependence.Stmt`
of `KPZ/Statements/SHF/Tsai.lean`, written out; the docstring there quotes the printed statement and says how the
Lean form departs from it. Frozen on 20 December 2026 with the authors' approval: a change of this statement, or of
a definition it uses, needs their approval.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace KPZ.SHF

/-- **Theorem D of paper 3, given Tsai's facts**: γ₀ does not depend on the mollifier. -/
theorem tsai_mollifierIndependence :
    ∀ θ : ℝ, TsaiFacts θ →
    ∀ (η₁ η₂ : Mollifier) (Ω₁ Ω₂ : Type) [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
      (P₁ : Measure Ω₁) (P₂ : Measure Ω₂) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
      (Z₁ : Flow Ω₁) (Z₂ : Flow Ω₂),
      IsRefLimitPoint η₁ P₁ Z₁ → IsRefLimitPoint η₂ P₂ Z₂ →
      gammaZero η₁ (thetaStar η₁) P₁ Z₁ = gammaZero η₂ (thetaStar η₂) P₂ Z₂ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact KPZ.SHF.Tsai.mollifierIndependence.proof
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZ.SHF
-- FROZEN_ANCHOR_SUFFIX_END
