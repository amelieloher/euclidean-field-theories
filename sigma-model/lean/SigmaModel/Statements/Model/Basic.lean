module

public import SigmaModel.Defs.Forms

/-!
# u.model.cost-dual, u.model.closable, u.model.semigroup

Common quantifiers for the finite-volume laws of L198–L208 and L239–L241.
-/

@[expose] public section

open MeasureTheory

namespace SigmaModel

/-- A predicate holds on rectangular tori and on finite conditional volumes,
including boxes in the plane. For a conditional volume the configuration is
only on the resampled sites. A predicate may impose its own nonemptiness condition. -/
def ForFiniteSpinLaws (P : {ι : Type} → [Fintype ι] → [MeasurableSpace ι] →
    {n : ℕ} → Measure (Config ι n) → Prop) : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (β : ℝ), 0 < β →
    (∀ (t w : ℕ) [NeZero t] [NeZero w], 3 ≤ t → 3 ≤ w → P (torusLaw β t w n)) ∧
    (∀ (t w : ℕ) (Q : Finset (Site t w)) (η : Config (Site t w) n), P (condLaw β Q η))

end SigmaModel
