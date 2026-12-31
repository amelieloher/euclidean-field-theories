module
-- FROZEN_ANCHOR_PREFIX_BEGIN

import KPZ.Proofs.SHF.FreeEnergy.TheoremD.Exchange
public import KPZ.Statements.SHF.FreeEnergy

/-!
# Theorem D of paper 3: the exchange of limits along a sequence

Source: `paper-shf/sections/01-introduction.tex:232-249`. The statement is `KPZ.SHF.TheoremD.partExchange.Stmt` of
`KPZ/Statements/SHF/FreeEnergy.lean`, written out; the docstring there quotes the printed statement and says how the
Lean form departs from it. Frozen on 20 December 2026 with the authors' approval: a change of this statement, or of
a definition it uses, needs their approval.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace KPZ.SHF

/-- **Theorem D of paper 3**: the exchange of limits along a sequence. -/
theorem theoremD_partExchange :
    ∀ (η : Mollifier) (v : ℕ → ℝ), (∀ k, 0 < v k) → Tendsto v atTop (𝓝 0) →
    ∀ (N : NoiseSequence) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (Z₀ : Flow Ω), IsRefLimitPoint η P Z₀ →
      FlowTendsto N.P (fun k => kernelFlow η (refCutoff (v k)) (v k) (N.ξ k)) P Z₀ →
      let γ := gammaZero η (thetaStar η) P Z₀ * Real.exp (-tuningConst η)
      Tendsto (fun k => velocity η (refCutoff (v k)) (v k) (N.P k) (N.ξ k)) atTop (𝓝 γ) ∧
      ∃ e : ℝ → ℝ, (∀ T, Tendsto (fun k => meanHeight η (refCutoff (v k)) (v k) (N.P k) (N.ξ k) T / T)
        atTop (𝓝 (e T))) ∧ Tendsto e atTop (𝓝 γ) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact KPZ.SHF.TheoremD.partExchange.proof
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZ.SHF
-- FROZEN_ANCHOR_SUFFIX_END
