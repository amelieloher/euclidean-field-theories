module

public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# b.grad.couplingLimit
P2:L3184–3188. Compact spin space and finite-dimensional velocities, at fixed volume.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace SigmaModel

/-- Joint tightness from compact spins and uniform second moments of velocities. -/
def ProbVelocityCompactness.Stmt : Prop :=
  ∀ (X E : Type*) [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (μ : ℕ → ProbabilityMeasure (X × E)) (C : ℝ≥0∞), C < ⊤ →
    (∀ m, (∫⁻ z, ENNReal.ofReal (‖z.2‖ ^ 2) ∂(μ m : Measure (X × E))) ≤ C) →
    ∃ (ν : ProbabilityMeasure (X × E)) (k : ℕ → ℕ),
      StrictMono k ∧ Tendsto (μ ∘ k) atTop (𝓝 ν)

/-- Pairings of continuous functions with uniformly bounded second moments converge.
Use the bounded spin differential and the second velocity moment. P2:L3188. -/
def ProbWeakPairing.Stmt : Prop :=
  ∀ (X : Type*) [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : ℕ → ProbabilityMeasure X) (ν : ProbabilityMeasure X),
    Tendsto μ atTop (𝓝 ν) →
    ∀ (f : X → ℝ) (C : ℝ≥0∞), Continuous f → C < ∞ →
      (∀ m, (∫⁻ x, ENNReal.ofReal (|f x| ^ 2) ∂(μ m : Measure X)) ≤ C) →
      (∀ m, Integrable f (μ m : Measure X)) ∧ Integrable f (ν : Measure X) ∧
      Tendsto (fun m => ∫ x, f x ∂(μ m : Measure X)) atTop
        (𝓝 (∫ x, f x ∂(ν : Measure X)))

end SigmaModel

