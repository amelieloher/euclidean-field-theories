module
-- FROZEN_ANCHOR_PREFIX_BEGIN

import KPZ.Proofs.Strong.TheoremC
public import KPZ.Statements.Strong.TheoremC

/-!
# Theorem C of paper 2: uniqueness of the stationary height in every strong limit

Source: `paper-strong/sections/01-introduction.tex:217-225`. The statement is `KPZ.Strong.TheoremC.Stmt` of
`KPZ/Statements/Strong/TheoremC.lean`, written out; the docstring there quotes the printed statement and says how
the Lean form departs from it. Frozen on 20 December 2026 with the authors' approval: a change of this statement, or
of a definition it uses, needs their approval.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.Strong

/-- **Theorem C of paper 2**: uniqueness of the stationary height in every strong limit. -/
theorem theoremC :
    ∀ η : Mollifier, ∀ V : ℝ, 0 < V →
      (∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (Z : Ω → Landscape × LimitHeight), IsStarStrongLimit η V P Z →
        ∀ᵐ ω ∂P, AttractsSublinearPerturbations (Z ω).1 (Z ω).2 0) ∧
      (∀ E : Set (ℝ × Plane), IsCompact E → ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
        ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (Z : Ω → Landscape × LimitHeight), IsStarStrongLimit η V P Z →
          ∀ S ≥ (1 : ℝ), ∃ A : Set Ω, NullMeasurableSet A P ∧
            P Aᶜ ≤ ENNReal.ofReal (C * S ^ (-c)) ∧
            ∀ ω ∈ A, ∀ T ≥ S, ∀ f : Height, HasAttractionGrowth T f →
              AttractsOn (Z ω).1 (Z ω).2 E T f) ∧
      (∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (Z : Ω → Landscape × LimitHeight), IsStarStrongLimit η V P Z →
        let μ := P.map (fun ω => limitHeightSlice (Z ω).2 0)
        IsLimitInvariantLaw (limitUnitLaw P Z) IsSublinear μ ∧
        ∀ ν, IsLimitInvariantLaw (limitUnitLaw P Z) IsSublinear ν → ν = μ) ∧
      ∀ (Ω Ω' : Type) [MeasurableSpace Ω] [MeasurableSpace Ω']
        (P : Measure Ω) (P' : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure P']
        (Z : Ω → Landscape × LimitHeight) (Z' : Ω' → Landscape × LimitHeight),
        IsStarStrongLimit η V P Z → IsStarStrongLimit η V P' Z' →
        P.map (fun ω => (Z ω).1) = P'.map (fun ω => (Z' ω).1) → P.map Z = P'.map Z' :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact KPZ.Strong.TheoremC.proof
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZ.Strong
-- FROZEN_ANCHOR_SUFFIX_END
