module
-- FROZEN_ANCHOR_PREFIX_BEGIN

import KPZ.Proofs.SHF.Stationary.Proposition.Regularity
public import KPZ.Statements.SHF.Stationary

/-!
# Theorem A of paper 3, last sentence: regularity of the stationary measure

Source: `paper-shf/sections/01-introduction.tex:90-102`. The statement is `KPZ.SHF.Stationary.partRegularity.Stmt`
of `KPZ/Statements/SHF/Stationary.lean`, written out; the docstring there quotes the printed statement and says how
the Lean form departs from it. Frozen on 20 December 2026 with the authors' approval: a change of this statement, or
of a definition it uses, needs their approval.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal CompactlySupported

namespace KPZ.SHF

/-- **Theorem A of paper 3, last sentence**: regularity of the stationary measure. -/
theorem stationary_partRegularity :
    ∀ (η : Mollifier) (θ : ℝ),
    (∀ (S : StationarySequence η (unitLength η θ)) (φ : ℕ → ℕ), StrictMono φ →
      ∀ (Ω : Type) [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P] (ν : ℝ≥0 → Ω → Measure Plane) (Z : Flow Ω) Ψ,
      StationaryConclusions η θ S φ P ν Z Ψ →
      (∀ᵐ ω ∂P, heatMass (unitLength η θ ^ 2) (ν 0 ω) 0 = 1) ∧
      ∀ t, ∀ᵐ ω ∂P, ∀ b : ℝ, 0 < b → ∀ y : Plane,
        0 < heatMass b (ν t ω) y ∧ heatMass b (ν t ω) y < ⊤) ∧
    (∀ B p : ℝ, 1 ≤ B → 1 ≤ p → ∃ C : ℝ,
      ∀ (S : StationarySequence η (unitLength η θ)) (φ : ℕ → ℕ), StrictMono φ →
        ∀ (Ω : Type) [MeasurableSpace Ω]
        (P : Measure Ω) [IsProbabilityMeasure P] (ν : ℝ≥0 → Ω → Measure Plane) (Z : Flow Ω) Ψ,
        StationaryConclusions η θ S φ P ν Z Ψ →
        ∀ (b : ℝ) (t : ℝ≥0) (y : Plane), B⁻¹ ≤ b → b ≤ B → (t : ℝ) ≤ B → ‖y‖ ≤ B →
          eLpNorm (fun ω => measureHeight b (ν t ω) y) (ENNReal.ofReal p) P ≤ ENNReal.ofReal C) ∧
    (∀ p : ℝ, 1 ≤ p → ∃ C : ℝ,
      ∀ (S : StationarySequence η (unitLength η θ)) (φ : ℕ → ℕ), StrictMono φ →
        ∀ (Ω : Type) [MeasurableSpace Ω]
        (P : Measure Ω) [IsProbabilityMeasure P] (ν : ℝ≥0 → Ω → Measure Plane) (Z : Flow Ω) Ψ,
        StationaryConclusions η θ S φ P ν Z Ψ → θ = thetaStar η →
        ∀ q : ℝ, 1 ≤ q → ∃ M : Ω → ℝ,
          (∀ᵐ ω ∂P, ∀ x : Plane, ‖x‖ ≤ q → |measureHeight 1 (ν 0 ω) x| ≤ M ω) ∧
          eLpNorm M (ENNReal.ofReal p) P ≤ ENNReal.ofReal (C * q ^ (3 / 4 : ℝ))) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact KPZ.SHF.Stationary.partRegularity.proof
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZ.SHF
-- FROZEN_ANCHOR_SUFFIX_END
