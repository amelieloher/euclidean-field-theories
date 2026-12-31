module

public import KPZ.Defs.Products

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.Foundations

/-- Cell coupling (Section 10.2).
The paper couples the noises by agreeing on the centered cell and using independent
noise elsewhere, so paths confined to the disk of radius `l/4` have identical weights.
Here one common realization gives the required almost sure restricted-mass identity
for each deterministic interval, active set and lifted pair of ends. The consumers
use the marginal laws, so the common realization is existential. Confinement is
tested during the active times, as in `restrictedMass`. The open cell has the same
restricted measure as the paper's half-open cell. The zero coupling is allowed. -/
def CellCoupling.Stmt : Prop :=
  ∀ (η : Mollifier) (l : ℝ≥0∞), 0 < l → l < ⊤ →
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (ξtorus : NoiseSpace l → Ω → ℝ) (ξplane : NoiseSpace ⊤ → Ω → ℝ),
      IsProbabilityMeasure P ∧ IsRegularWhiteNoise l ξtorus P ∧
      IsRegularWhiteNoise ⊤ ξplane P ∧
      ∀ (d v : ℝ), 0 < d → 0 ≤ v → ENNReal.ofReal d ≤ l →
      ∀ (s t : ℝ), s < t → ∀ (I : Set ℝ), IsActiveSet I → ∀ x y : Plane,
      let ν : Kernel Ω (Plane × Plane) := Kernel.const Ω (Measure.dirac (x, y))
      let B := Metric.closedBall (0 : Plane) (l.toReal / 4)
      restrictedMass η d v ξtorus I s t ν B =ᵐ[P]
        restrictedMass η d v ξplane I s t ν B

end KPZ.Foundations
