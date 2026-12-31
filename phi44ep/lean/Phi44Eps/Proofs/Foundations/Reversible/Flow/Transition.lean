module

public import Phi44Eps.Proofs.Foundations.Reversible.Flow.PathContinuity
public import Phi44Eps.Proofs.Foundations.Reversible.Wiener.Basic
public import Mathlib.Probability.Kernel.Composition.Prod
public import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Transition kernels of the gradient diffusion

The transition kernel is the image of the law of the driving path under the pathwise solution. The Wiener law
scaled by `√2` realizes the variance rate two.

Background for the finite reversible diffusions (paper `paper/phi44eps.tex`, lines 5673, 6137). Ported from
the formalization of the four-dimensional model, `Phi44/Proofs/S1314/TorusRev`.
-/

public section

open MeasureTheory ProbabilityTheory InnerProductSpace
open scoped NNReal

namespace Phi44Eps.Proofs.Reversible.Flow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E]

/-- At time `t`, push forward the law of the additive driver by the solution
with the prescribed initial value. -/
@[expose] noncomputable def gradientDiffusionKernel
    [CompleteSpace E] [FiniteDimensional ℝ E] [BorelSpace E]
    (Ψ : E → ℝ) (hΨ : ContDiff ℝ 2 Ψ) (K : ℝ)
    (hess : ∀ x u : E, -K * ‖u‖ ^ 2 ≤ ⟪u, Energy.hess Ψ x u⟫_ℝ)
    (ν : Measure C(ℝ≥0, E)) [IsProbabilityMeasure ν] (t : ℝ≥0) : Kernel E E :=
  Kernel.mapOfMeasurable (Kernel.id ×ₖ Kernel.const E ν)
    (fun p => gradientDiffusionPath Ψ hΨ K hess p.1 p.2 t)
    (continuous_gradientDiffusionPath_eval Ψ hΨ K hess t).measurable

variable [CompleteSpace E] [FiniteDimensional ℝ E] [BorelSpace E]
variable (Ψ : E → ℝ) (hΨ : ContDiff ℝ 2 Ψ) (K : ℝ)
  (hess : ∀ x u : E, -K * ‖u‖ ^ 2 ≤ ⟪u, Energy.hess Ψ x u⟫_ℝ)

/-- The transition kernel acts by averaging over the driving path. -/
theorem gradientDiffusionKernel_apply (ν : Measure C(ℝ≥0, E)) [IsProbabilityMeasure ν]
    (t : ℝ≥0) (x : E) :
    gradientDiffusionKernel Ψ hΨ K hess ν t x =
      ν.map (fun w => gradientDiffusionPath Ψ hΨ K hess x w t) := by
  let F (p : E × C(ℝ≥0, E)) := gradientDiffusionPath Ψ hΨ K hess p.1 p.2 t
  have hF : Measurable F := (continuous_gradientDiffusionPath_eval Ψ hΨ K hess t).measurable
  rw [gradientDiffusionKernel, Kernel.mapOfMeasurable_eq_map, Kernel.map_apply _ hF,
    Kernel.prod_apply, Kernel.const_apply, Kernel.id_apply, Measure.dirac_prod,
    Measure.map_map hF (measurable_prodMk_left : Measurable (Prod.mk x))]
  rfl

instance gradientDiffusionKernel_isMarkov (ν : Measure C(ℝ≥0, E)) [IsProbabilityMeasure ν]
    (t : ℝ≥0) : IsMarkovKernel (gradientDiffusionKernel Ψ hΨ K hess ν t) := by
  unfold gradientDiffusionKernel
  rw [Kernel.mapOfMeasurable_eq_map]
  exact Kernel.IsMarkovKernel.map _ (continuous_gradientDiffusionPath_eval Ψ hΨ K hess t).measurable

/-- At time zero the transition is the identity kernel. -/
theorem gradientDiffusionKernel_zero (ν : Measure C(ℝ≥0, E)) [IsProbabilityMeasure ν] :
    gradientDiffusionKernel Ψ hΨ K hess ν 0 = Kernel.id := by
  ext1 x
  rw [gradientDiffusionKernel_apply, Kernel.id_apply]
  have h (w : C(ℝ≥0, E)) : gradientDiffusionPath Ψ hΨ K hess x w 0 = x := by
    rw [gradientDiffusionPath_apply]
    simp
  simp only [h, Measure.map_const, measure_univ, one_smul]

/-- The Brownian transition kernel, with noise coefficient `√2`. -/
@[expose] noncomputable def gradientBrownianKernel {ι : Type*} [Fintype ι]
    (Ψ : EuclideanSpace ℝ ι → ℝ) (hΨ : ContDiff ℝ 2 Ψ) (K : ℝ)
    (hess : ∀ x u : EuclideanSpace ℝ ι, -K * ‖u‖ ^ 2 ≤ ⟪u, Energy.hess Ψ x u⟫_ℝ)
    (t : ℝ≥0) : Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι) :=
  let ν := (Wiener.wienerMeasure ι).map (fun w => Real.sqrt 2 • w)
  letI : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff
      (continuous_const_smul _).measurable.aemeasurable).2 inferInstance
  gradientDiffusionKernel Ψ hΨ K hess ν t

/-- The Brownian kernel is the law of the solution driven by `√2 B` from its
given starting point. -/
theorem gradientBrownianKernel_apply {ι : Type*} [Fintype ι]
    (Ψ : EuclideanSpace ℝ ι → ℝ) (hΨ : ContDiff ℝ 2 Ψ) (K : ℝ)
    (hess : ∀ x u : EuclideanSpace ℝ ι, -K * ‖u‖ ^ 2 ≤ ⟪u, Energy.hess Ψ x u⟫_ℝ)
    (t : ℝ≥0) (x : EuclideanSpace ℝ ι) :
    gradientBrownianKernel Ψ hΨ K hess t x =
      (Wiener.wienerMeasure ι).map (fun w =>
        gradientDiffusionPath Ψ hΨ K hess x (Real.sqrt 2 • w) t) := by
  have hc : Continuous (fun w : Wiener.WienerPath ι => gradientDiffusionPath Ψ hΨ K hess x w t) :=
    (continuous_gradientDiffusionPath_eval Ψ hΨ K hess t).comp
      (continuous_const.prodMk continuous_id)
  rw [gradientBrownianKernel, gradientDiffusionKernel_apply,
    Measure.map_map hc.measurable (continuous_const_smul _).measurable]
  rfl

end Phi44Eps.Proofs.Reversible.Flow
