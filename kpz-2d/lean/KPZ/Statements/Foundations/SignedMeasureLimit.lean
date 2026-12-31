module

public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import Mathlib.Order.Filter.ENNReal

/-! Finite signed measures are complete in total variation. -/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace KPZ.Foundations

/-- A sequence of finite signed measures that is Cauchy in total variation converges in
total variation. Used for the limits of the coefficients in Steps 3 and 4 of the proof of
Theorem 6.4. Mathlib has no norm on `VectorMeasure`. -/
def SignedMeasureVariationLimit.Stmt : Prop :=
  ∀ (α : Type) [MeasurableSpace α] (ν : ℕ → SignedMeasure α),
    (∀ ε : ℝ, 0 < ε → ∃ N, ∀ p q, N ≤ p → N ≤ q →
      (ν p - ν q).totalVariation Set.univ ≤ ENNReal.ofReal ε) →
    ∃ ν' : SignedMeasure α, Tendsto (fun p => (ν p - ν').totalVariation Set.univ) atTop (𝓝 0)

end KPZ.Foundations
