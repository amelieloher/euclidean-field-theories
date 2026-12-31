module

public import Phi44.Proofs.S1314.TorusRev.Infra.Semigroup.AveragedGradient
public import Phi44.Proofs.S1314.TorusRev.Infra.Semigroup.Transition
public import Mathlib.Probability.Kernel.Invariance
public import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Estimates for Brownian gradient diffusions

The derivative of the Brownian transition average in the derivative of the flow in the Langevin dynamics of the paper and the estimates in
`BEgrad` (
proof of `bothmeanlink`).
-/

public section

open MeasureTheory ProbabilityTheory InnerProductSpace Filter
open scoped Gradient NNReal Topology

namespace Phi44.Proofs.TorusRev.Infra

variable {ι : Type*} [Fintype ι]

/-- the derivative of the flow (ii) for the Brownian transition kernel. The expectation uses
the law of the driving path `√2 B`. -/
theorem conditionalDerivativeFlow_brownian_gradient
    (Ψ : EuclideanSpace ℝ ι → ℝ) (hΨ : ContDiff ℝ 2 Ψ) (K : ℝ)
    (hess : ∀ x u : EuclideanSpace ℝ ι, -K * ‖u‖ ^ 2 ≤ ⟪u, HelfferSjostrand.hess Ψ x u⟫_ℝ)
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

end Phi44.Proofs.TorusRev.Infra
