module
-- FROZEN_ANCHOR_PREFIX_BEGIN

import KPZ.Proofs.SHF.Tsai
public import KPZ.Statements.SHF.Tsai

/-!
# Theorem D of paper 3, given Tsai's facts: the exchange of limits as v → 0

Source: `paper-shf/sections/01-introduction.tex:232-249`. The statement is `KPZ.SHF.Tsai.exchange.Stmt` of
`KPZ/Statements/SHF/Tsai.lean`, written out; the docstring there quotes the printed statement and says how the Lean
form departs from it. Frozen on 20 December 2026 with the authors' approval: a change of this statement, or of a
definition it uses, needs their approval.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace KPZ.SHF

/-- **Theorem D of paper 3, given Tsai's facts**: the exchange of limits as v → 0. -/
theorem tsai_exchange :
    ∀ η : Mollifier, TsaiFacts (thetaStar η) →
    ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] (Z₀ : Flow Ω₀),
      IsRefLimitPoint η P₀ Z₀ →
      let γ := gammaZero η (thetaStar η) P₀ Z₀ * Real.exp (-tuningConst η)
      ∃ eT : ℝ → ℝ, Tendsto eT atTop (𝓝 γ) ∧
      ∀ T : ℝ, 2 ≤ T → ∀ e : ℝ, 0 < e → ∃ v₀ : ℝ, 0 < v₀ ∧ ∀ v : ℝ, 0 < v → v < v₀ →
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
        |meanHeight η (refCutoff v) v P ξ T / T - eT T| < e :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact KPZ.SHF.Tsai.exchange.proof
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZ.SHF
-- FROZEN_ANCHOR_SUFFIX_END
