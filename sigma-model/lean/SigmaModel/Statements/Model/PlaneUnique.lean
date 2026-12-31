module

public import SigmaModel.Defs.Plane

/-!
# u.model.plane-unique

The relation of L243–L246 determines a probability law at each inverse temperature.
Used by t.mass, t.slow and t.point when they speak of the periodic plane limit
(L307–L318, L446–L450, L469–L482). The limit for the constant test gives unit mass.


-/

@[expose] public section

open MeasureTheory

namespace SigmaModel

/-- Testing on the empty support gives unit mass, even without a finiteness hypothesis. -/
def PlaneProbability.Stmt : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (β : ℝ) (μ : Measure (Config (Site 0 0) n)),
    IsPlaneLimit β μ → IsProbabilityMeasure μ

/-- Continuous cylinder tests uniquely determine the periodic plane limit. -/
def PlaneUnique.Stmt : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (β : ℝ) (μ ν : Measure (Config (Site 0 0) n)),
    IsPlaneLimit β μ → IsPlaneLimit β ν → μ = ν

end SigmaModel
