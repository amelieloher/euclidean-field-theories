module

public import Phi44.Proofs.S1314.TorusRev.Infra.Semigroup.Transition
public import Phi44.Proofs.S1314.TorusRev.Infra.Semigroup.KernelFlow
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Phi44.Proofs.S1314.TorusRev.Infra.Semigroup.Variational
import Phi44.Proofs.S1314.TorusRev.Infra.Semigroup.EntropyCalculus
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Differentiating the transition averages

The formula in the derivative of the flow (ii),
extracted from the Langevin dynamics of the paper, and the
gradient estimate of the Langevin dynamics of the paper.
The uniform Lipschitz comparison in the initial state supplies a bound for
differentiation under the path integral.
-/

public section

open MeasureTheory ProbabilityTheory InnerProductSpace Filter Set
open scoped Gradient NNReal Topology

namespace Phi44.Proofs.TorusRev.Infra

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [CompleteSpace E] [FiniteDimensional ℝ E]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
private theorem semigroupC1b_lipschitz {f : E → ℝ} (hf : SemigroupC1b f) {L : ℝ≥0}
    (hL : ∀ x, ‖∇ f x‖ ≤ (L : ℝ)) : LipschitzWith L f := by
  refine lipschitzWith_of_nnnorm_fderiv_le (hf.contDiff.differentiable (by simp)) fun x => ?_
  apply NNReal.coe_le_coe.mp
  rw [coe_nnnorm, ← toDual_gradient, (toDual ℝ E).norm_map]
  exact hL x

omit [MeasurableSpace E] [BorelSpace E] in
private theorem gradientDiffusionPath_hasFDerivAt
    (Ψ : E → ℝ) (hΨ : ContDiff ℝ 2 Ψ) (K : ℝ)
    (hess : ∀ x u : E, -K * ‖u‖ ^ 2 ≤ ⟪u, HelfferSjostrand.hess Ψ x u⟫_ℝ)
    (w : C(ℝ≥0, E)) (t : ℝ≥0) (x : E) :
    let F (z : E) := gradientDiffusionPath Ψ hΨ K hess z w t
    HasFDerivAt F (fderiv ℝ F x) x := by
  intro F
  obtain ⟨A, _, _, hA⟩ := conditionalDerivativeFlow_path_variational Ψ hΨ K hess x w
    (T := t) t.2
  have ha := hA t (right_mem_Icc.mpr t.2)
  simp only [Real.toNNReal_coe] at ha
  exact ha.fderiv ▸ ha

/-- the derivative of the flow (ii) from `conditional#derivative-flow`: the gradient of the
transition average of a bounded `C¹` test is the average of its gradient
pulled back by the initial-value derivative. The theorem holds for any
probability law on the additive paths, including the variance-two Wiener law. -/
theorem conditionalDerivativeFlow_expectation_gradient
    (Ψ : E → ℝ) (hΨ : ContDiff ℝ 2 Ψ) (K : ℝ)
    (hess : ∀ x u : E, -K * ‖u‖ ^ 2 ≤ ⟪u, HelfferSjostrand.hess Ψ x u⟫_ℝ)
    (ν : Measure C(ℝ≥0, E)) [IsProbabilityMeasure ν]
    (t : ℝ≥0) {f : E → ℝ} (hf : SemigroupC1b f) (x : E) :
    let X (z : E) (w : C(ℝ≥0, E)) := gradientDiffusionPath Ψ hΨ K hess z w t
    let A (w : C(ℝ≥0, E)) := fderiv ℝ (fun z => X z w) x
    Integrable (fun w => (A w).adjoint (∇ f (X x w))) ν ∧
    HasGradientAt (fun z => ∫ y, f y ∂gradientDiffusionKernel Ψ hΨ K hess ν t z)
      (∫ w, (A w).adjoint (∇ f (X x w)) ∂ν) x := by
  intro X A
  let F (z : E) (w : C(ℝ≥0, E)) := f (X z w)
  let F' (w : C(ℝ≥0, E)) := fderiv ℝ (fun z => F z w) x
  have hX : Continuous (Function.uncurry X) := continuous_gradientDiffusionPath_eval Ψ hΨ K hess t
  have hF : Continuous (Function.uncurry (fun w z => F z w)) :=
    hf.contDiff.continuous.comp (hX.comp continuous_swap)
  have hFc (z : E) : Continuous (F z) := hF.comp (continuous_id.prodMk continuous_const)
  have hF'm : Measurable F' := (measurable_fderiv_with_param ℝ hF).comp measurable_prodMk_right
  obtain ⟨M, hM⟩ := hf.bounded
  obtain ⟨L, hL⟩ := hf.grad_bounded
  let L' : ℝ≥0 := ⟨max L 0, le_max_right _ _⟩
  let B := (L' : ℝ) * Real.exp (K * (t : ℝ))
  have hLip := semigroupC1b_lipschitz hf (L := L') (fun z => (hL z).trans (le_max_left _ _))
  have hd (w : C(ℝ≥0, E)) :
      HasFDerivAt (fun z => F z w) ((fderiv ℝ f (X x w)).comp (A w)) x :=
    ((hf.contDiff.differentiable (by simp) (X x w)).hasFDerivAt).comp x
      (gradientDiffusionPath_hasFDerivAt Ψ hΨ K hess w t x)
  obtain ⟨hi, hder⟩ := hasFDerivAt_integral_of_dominated_loc_of_lip'
    (μ := ν) (F := F) (F' := F') (s := univ) (x₀ := x) (bound := fun _ => B) univ_mem
    (fun z _ => (hFc z).aestronglyMeasurable)
    (semigroupIntegrableOfBound (hFc x).measurable (fun w => hM (X x w)))
    hF'm.aestronglyMeasurable
    (ae_of_all _ fun w z _ => by
      exact (hLip.norm_sub_le (X z w) (X x w)).trans
        ((mul_le_mul_of_nonneg_left (gradientDiffusionPath_sub_le Ψ hΨ K hess z x w t) L'.2).trans_eq (mul_assoc _ _ _).symm))
    (integrable_const B)
    (ae_of_all _ fun w => (hd w).differentiableAt.hasFDerivAt)
  have he (w : C(ℝ≥0, E)) : (toDual ℝ E).symm (F' w) = (A w).adjoint (∇ f (X x w)) := by
    apply (toDual ℝ E).injective
    rw [(toDual ℝ E).apply_symm_apply]
    ext z
    rw [toDual_apply_apply,
      ContinuousLinearMap.adjoint_inner_left, inner_gradient_left, show F' w = _ from (hd w).fderiv]
    rfl
  let D := (toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hD (w : C(ℝ≥0, E)) : D (F' w) = (A w).adjoint (∇ f (X x w)) := he w
  have hiD : Integrable (fun w => (A w).adjoint (∇ f (X x w))) ν :=
    (D.integrable_comp hi).congr (ae_of_all _ hD)
  have hmean (z : E) : (∫ y, f y ∂gradientDiffusionKernel Ψ hΨ K hess ν t z) =
      ∫ w, F z w ∂ν := by
    rw [gradientDiffusionKernel_apply, integral_map]
    · exact (hX.comp (continuous_const.prodMk continuous_id)).measurable.aemeasurable
    · exact hf.contDiff.continuous.aestronglyMeasurable
  refine ⟨hiD, ?_⟩
  simp_rw [hmean, ← hD]
  rw [D.integral_comp_comm hi]
  exact hder.hasGradientAt

end Phi44.Proofs.TorusRev.Infra
