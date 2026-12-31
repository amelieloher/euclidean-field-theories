module

public import SigmaModel.Defs.Moves.Selection

/-!
# u.cpt.local-drop-test, u.cpt.mark-mass (P2:L1694–1700, L1726–1738, L1748–1758)

Local finite differences and smoothing before the failure weights are normalized.
-/

@[expose] public section

open SigmaModel.Compact MeasureTheory
open scoped ContDiff
namespace SigmaModel

/-- The ordinary multiplier and the activated high-mass multipliers cover
every running input. P2:L1698–1700. -/
def CompactSwitchWeights.Stmt : Prop :=
  ∀ (I : Type) [Fintype I] (v : I → ℝ), (∀ x, 0 ≤ v x ∧ v x ≤ 1) →
    1 ≤ (∏ x, v x) + ∑ x, (1 - v x) ∧
    ((1 : ℝ) / (1 + Fintype.card I) ≤ ∏ x, v x ∨
      ∃ x, (1 : ℝ) / (1 + Fintype.card I) ≤ 1 - v x)

/-- Positive mark mass in a finite uniform mixture, including noise choices
(with a unit reference probability) and descending direction caps.
P2:L1748–1753. -/
def CompactCandidateMass.Stmt : Prop :=
  ∀ (J : Type) [Fintype J] [Nonempty J]
    (Ω : J → Type) [∀ j, MeasurableSpace (Ω j)]
    (ν : ∀ j, Measure (Ω j)) [∀ j, IsProbabilityMeasure (ν j)]
    (w : ∀ j, Ω j → ℝ),
    (∀ j, Integrable (w j) (ν j)) → (∀ j z, 0 ≤ w j z) →
    ∀ (κ a : ℝ), 0 < κ → 0 < a →
    (∃ (j : J) (S : Set (Ω j)), MeasurableSet S ∧ ENNReal.ofReal a ≤ ν j S ∧
      ∀ z ∈ S, κ ≤ w j z) →
      κ * a / Fintype.card J ≤
        (∑ j, ∫ z, w j z ∂ν j) / Fintype.card J

end SigmaModel
