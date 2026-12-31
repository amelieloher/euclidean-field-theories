module

public import Phi44Eps.Proofs.Foundations.Reversible.Flow.BrownianAverage
public import Phi44Eps.Proofs.Foundations.Reversible.Energy.Potential
public import Mathlib.Probability.Kernel.Invariance
import Phi44Eps.Proofs.Foundations.Reversible.Flow.WeakEvolution
import Phi44Eps.Proofs.Foundations.Reversible.Flow.TestApproximation
import Phi44Eps.Proofs.Foundations.Reversible.Flow.EntropyCalculus
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Gibbs invariance of the Brownian semigroup

Invariance follows by testing the weak evolution against one; bounded continuous observables identify the
measures.

Background for the finite reversible diffusions (paper `paper/phi44eps.tex`, lines 5673, 6137). Ported from
the formalization of the four-dimensional model, `Phi44/Proofs/S1314/TorusRev`.
-/

public section

open MeasureTheory ProbabilityTheory InnerProductSpace Set Filter
open scoped Gradient NNReal Topology ContDiff

namespace Phi44Eps.Proofs.Reversible.Flow

open Energy

variable {ι : Type*} [Fintype ι]
variable (Ψ : EuclideanSpace ℝ ι → ℝ) (hΨ : ContDiff ℝ 2 Ψ) (K : ℝ)
  (hess : ∀ x u : EuclideanSpace ℝ ι, -K * ‖u‖ ^ 2 ≤ ⟪u, Energy.hess Ψ x u⟫_ℝ)
  (hZ : Integrable (fun x => Real.exp (-Ψ x)))

include hZ

theorem semigroupBrownian_invariant_c1 {f : EuclideanSpace ℝ ι → ℝ}
    (hf : SemigroupC1b f) (t : ℝ≥0) :
    (∫ x, gradientBrownianAverage Ψ hΨ K hess t f hf.gradientBrownian_integrable x ∂gibbs Ψ) = ∫ x, f x ∂gibbs Ψ := by
  apply sub_eq_zero.mp
  simpa only [one_mul, gradient_fun_const, inner_zero_left, integral_zero, neg_zero,
    intervalIntegral.integral_zero] using
    semigroupBrownian_paired_evolution Ψ hΨ K hess hZ hf (semigroupC1b_const 1) t

/-- The Brownian semigroup preserves the Gibbs law . -/
theorem semigroupBrownian_invariant (t : ℝ≥0) :
    (gradientBrownianKernel Ψ hΨ K hess t).Invariant (gibbs Ψ) := by
  let μ := gibbs Ψ
  let κ := gradientBrownianKernel Ψ hΨ K hess t
  let ν := κ ∘ₘ μ
  let : IsProbabilityMeasure μ := isProbabilityMeasure_tilted hZ
  let : IsMarkovKernel κ := gradientBrownianKernel_isMarkov _ _ _ _ _
  let : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (κ ∘ₘ μ))
  change ν = μ
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  have hb (x : EuclideanSpace ℝ ι) : ‖f x‖ ≤ ‖f‖ := BoundedContinuousFunction.norm_coe_le_norm f x
  obtain ⟨u, huc, hUb, hlim⟩ := semigroupApprox_bounded_continuous f.continuous hb
  have htend (ρ : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure ρ] :
      Tendsto (fun n => ∫ x, u n x ∂ρ) atTop (𝓝 (∫ x, f x ∂ρ)) :=
    tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
      (fun n => (huc n).1.continuous.aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ (hUb n)) (ae_of_all _ hlim)
  apply tendsto_nhds_unique_of_eventuallyEq (htend ν) (htend μ)
  refine Eventually.of_forall fun n => ?_
  have hi : Integrable (u n) ν :=
    semigroupIntegrableOfBound (huc n).1.continuous.measurable (hUb n)
  have he : ν = (κ ∘ₖ Kernel.const Unit μ) () :=
    Measure.comp_eq_comp_const_apply
  change (∫ x, u n x ∂ν) = ∫ x, u n x ∂μ
  rw [he] at hi ⊢
  rw [Kernel.integral_comp hi]
  exact semigroupBrownian_invariant_c1 Ψ hΨ K hess hZ
    (semigroupC1b_of_compact ((huc n).1.of_le (by simp)) (huc n).2) t

end Phi44Eps.Proofs.Reversible.Flow
