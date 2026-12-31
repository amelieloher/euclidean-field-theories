module

public import Phi44Eps.Proofs.Foundations.Reversible.Flow.AveragedGradient
public import Phi44Eps.Proofs.Foundations.Reversible.Flow.Transition
public import Mathlib.Probability.Kernel.Invariance
public import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Estimates for Brownian gradient diffusions

The derivative of the average over the Brownian transition, and its bound.

Background for the finite reversible diffusions (paper `paper/phi44eps.tex`, lines 5673, 6137). Ported from
the formalization of the four-dimensional model, `Phi44/Proofs/S1314/TorusRev`.
-/

public section

open MeasureTheory ProbabilityTheory InnerProductSpace Filter
open scoped Gradient NNReal Topology

namespace Phi44Eps.Proofs.Reversible.Flow

variable {ι : Type*} [Fintype ι]

/-- The gradient of the average for the Brownian transition kernel. The expectation uses
the law of the driving path `√2 B`. -/
theorem conditionalDerivativeFlow_brownian_gradient
    (Ψ : EuclideanSpace ℝ ι → ℝ) (hΨ : ContDiff ℝ 2 Ψ) (K : ℝ)
    (hess : ∀ x u : EuclideanSpace ℝ ι, -K * ‖u‖ ^ 2 ≤ ⟪u, Energy.hess Ψ x u⟫_ℝ)
    (t : ℝ≥0) {f : EuclideanSpace ℝ ι → ℝ} (hf : SemigroupC1b f) (x : EuclideanSpace ℝ ι) :
    let ν := (Wiener.wienerMeasure ι).map (fun w => Real.sqrt 2 • w)
    let X (z : EuclideanSpace ℝ ι) (w : Wiener.WienerPath ι) := gradientDiffusionPath Ψ hΨ K hess z w t
    let A (w : Wiener.WienerPath ι) := fderiv ℝ (fun z => X z w) x
    Integrable (fun w => (A w).adjoint (∇ f (X x w))) ν ∧
    HasGradientAt (fun z => ∫ y, f y ∂gradientBrownianKernel Ψ hΨ K hess t z)
      (∫ w, (A w).adjoint (∇ f (X x w)) ∂ν) x := by
  dsimp only
  let ν := (Wiener.wienerMeasure ι).map (fun w => Real.sqrt 2 • w)
  let : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff
    (continuous_const_smul _).measurable.aemeasurable).2 inferInstance
  exact conditionalDerivativeFlow_expectation_gradient Ψ hΨ K hess ν t hf x

end Phi44Eps.Proofs.Reversible.Flow
