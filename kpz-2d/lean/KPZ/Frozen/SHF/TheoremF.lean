module
-- FROZEN_ANCHOR_PREFIX_BEGIN

import KPZ.Proofs.SHF.StrongLimits.TheoremF
public import KPZ.Statements.SHF.StrongLimits

/-!
# Theorem F of paper 3: limits of the flow at large times are strong limits

Source: `paper-shf/sections/01-introduction.tex:300-314`. The statement is `KPZ.SHF.TheoremF.Stmt` of
`KPZ/Statements/SHF/StrongLimits.lean`, written out; the docstring there quotes the printed statement and says how
the Lean form departs from it. Frozen on 20 December 2026 with the authors' approval: a change of this statement, or
of a definition it uses, needs their approval.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace KPZ.SHF

/-- **Theorem F of paper 3**: limits of the flow at large times are strong limits. -/
theorem theoremF :
    ∀ (η : Mollifier) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (Z₀ : Flow Ω), IsRefLimitPoint η P Z₀ →
    ∀ T : ℕ → ℝ, Tendsto T atTop atTop →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (_ : IsProbabilityMeasure P')
        (W : Ω' → Landscape × LimitHeight), IsStrongLimit η 1 P' W ∧
        (∀ (n : ℕ) (st : Fin n → OrderedTimes),
          TendstoInDistribution (fun k ω i => flowLandscape P Z₀ (T (φ k)) (st i) ω) atTop
            (fun ω i => kernelSlice (W ω).1 (st i)) (fun _ => P) P' ∧
          TendstoInDistribution
            (fun k ω i => flowLandscapeAt η (thetaStar η + Real.log (T (φ k))) P
              (dilate (unitLength η (thetaStar η + Real.log (T (φ k)))) Z₀) (st i) ω) atTop
            (fun ω i => kernelSlice (W ω).1 (st i)) (fun _ => P) P') ∧
        ∀ (t : ℝ) (ht : 0 < t),
          Tendsto (fun k => flowSize P Z₀ 1 (t * T (φ k)) / flowSize P Z₀ 1 (T (φ k))) atTop
            (𝓝 (limitSize P' (fun ω => (W ω).1) t ht)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact KPZ.SHF.TheoremF.proof
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZ.SHF
-- FROZEN_ANCHOR_SUFFIX_END
