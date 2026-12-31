module

public import SigmaModel.Defs.Dynamics
public import SigmaModel.Statements.Bg.Laws.Basic

/-!
# b.wasserstein

`FieldRates` is stated with `CoupledWithin` on the direction and a path. These statements give its calculus,
and the separability of the Sobolev space, from which the two product spaces are standard Borel.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

universe u v w x

namespace SigmaModel.Bg

/-- The Sobolev space of the paths of Theorem G is separable. -/
def HNegSeparable.Stmt : Prop :=
  ∀ (n : ℕ) (ε : ℝ), SecondCountableTopology (HNeg n ε)

/-- The calculus of `CoupledWithin`, whose cost is the sum of the two squared distances (L504-L507): joint
realisation, symmetry, Lipschitz maps, triangle. Steps 1 and 3 of p.field.rate (L8268-L8304). -/
def CoupledWithinCalculus.Stmt : Prop :=
  ∀ (A : Type u) (S : Type v) (T : Type w)
    [PseudoEMetricSpace A] [SecondCountableTopology A] [MeasurableSpace A] [BorelSpace A]
    [PseudoEMetricSpace S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    [PseudoEMetricSpace T] [SecondCountableTopology T] [MeasurableSpace T] [BorelSpace T],
    (∀ (Ω : Type x) [MeasurableSpace Ω] (P : Measure Ω) (Z Z' : Ω → A × S) (c : ℝ),
      AEMeasurable Z P → AEMeasurable Z' P →
      ∫⁻ o, edist (Z o).1 (Z' o).1 ^ 2 + edist (Z o).2 (Z' o).2 ^ 2 ∂P ≤ ENNReal.ofReal (c ^ 2) →
      CoupledWithin (P.map Z) (P.map Z') c) ∧
    (∀ (μ ν : Measure (A × S)) (c : ℝ), CoupledWithin μ ν c → CoupledWithin ν μ c) ∧
    (∀ (μ ν : Measure (A × S)) (c : ℝ) (L : ℝ≥0) (F : A × S → A × T), Measurable F →
      (∀ p q, edist (F p).1 (F q).1 ^ 2 + edist (F p).2 (F q).2 ^ 2 ≤
        (L : ℝ≥0∞) ^ 2 * (edist p.1 q.1 ^ 2 + edist p.2 q.2 ^ 2)) →
      CoupledWithin μ ν c → CoupledWithin (μ.map F) (ν.map F) (L * c)) ∧
    (∀ [StandardBorelSpace A] [StandardBorelSpace S] (μ ν ξ : Measure (A × S)) [IsProbabilityMeasure ν]
      (c d : ℝ), 0 ≤ c → 0 ≤ d →
      CoupledWithin μ ν c → CoupledWithin ν ξ d → CoupledWithin μ ξ (c + d))

end SigmaModel.Bg
