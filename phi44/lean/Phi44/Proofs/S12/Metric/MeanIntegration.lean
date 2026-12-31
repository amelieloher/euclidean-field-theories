module

public import Phi44.Proofs.S12.Metric.JointLaw
import all Phi44.Proofs.S12.Metric.JointLaw
public import Phi44.Proofs.S12.Metric.MeanLink

/-!
# Disintegrating the two means of one step

The joint-law mean of the link equation and the mean of the
transported form are computed by integrating their conditional
identities first. The joint integrability hypotheses ensure that
these are genuine Bochner integrals.
-/

open Filter MeasureTheory ProbabilityTheory Matrix Finset
open scoped Matrix

namespace Phi44.Proofs

variable {b N : ℕ} [NeZero b] [NeZero N]
variable {μ : Measure (TorusField N)} [IsProbabilityMeasure μ]
variable {V : TorusField (b * N) → ℝ} (hV : Measurable V)

private theorem metric_conditionalKernel_apply (s : TorusField N) :
    metric_conditionalKernel hV s = conditionalLaw b V s := rfl

private theorem metric_joint_integral_const
    (hprob : ∀ s, IsProbabilityMeasure (conditionalLaw b V s))
    (F : TorusField N × TorusField (b * N) → ℝ)
    (hF : Integrable F (μ ⊗ₘ metric_conditionalKernel hV))
    {a : ℝ} (h : ∀ s, ∫ φ, F (s, φ) ∂conditionalLaw b V s = a) :
    ∫ p, F p ∂(μ ⊗ₘ metric_conditionalKernel hV) = a := by
  let : IsMarkovKernel (metric_conditionalKernel hV) := metric_conditionalKernel_markov hV hprob
  rw [Measure.integral_compProd hF]
  simp_rw [metric_conditionalKernel_apply hV, h]
  rw [integral_const, probReal_univ, one_smul]

/-- Joint-law version of the mean link equation at paper line 3982. -/
public theorem metric_joint_mean_link (hGrad : ConditionalExpectation.Gradient.Stmt)
    (hV' : HasBoundedHigherDerivs V) {c : ℝ} (hc : 0 < c)
    (hH : ∀ s : TorusField N, HessianGE c (conditionalPotential b V s))
    (hprob : ∀ s, IsProbabilityMeasure (conditionalLaw b V s))
    {J : TorusField N → TorusField (b * N) → Matrix (TorusSite (b * N)) (TorusSite N) ℝ}
    (hJ : ∀ s, IsTransfer b V s (J s))
    (u : TorusSite (b * N)) (y : TorusSite N)
    (hInt : Integrable (fun p => ((hessian V p.2 + (blockAvg b N)ᵀ * blockAvg b N) *
      J p.1 p.2) u y) (μ ⊗ₘ metric_conditionalKernel hV)) :
    ∫ p, ((hessian V p.2 + (blockAvg b N)ᵀ * blockAvg b N) *
      J p.1 p.2) u y ∂(μ ⊗ₘ metric_conditionalKernel hV) = (blockAvg b N) y u :=
  metric_joint_integral_const hV hprob _ hInt
    (fun s => (metric_conditional_mean_link hGrad hV' hc hH hJ s u y).2)

/-- The mean transported form is the normalized joint expectation of
the fine form surrounded by the two links. -/
public theorem metric_joint_mean_transport (hprob : ∀ s, IsProbabilityMeasure (conditionalLaw b V s))
    (J : TorusField N → TorusField (b * N) → Matrix (TorusSite (b * N)) (TorusSite N) ℝ)
    (Q : TorusField (b * N) → Matrix (TorusSite (b * N)) (TorusSite (b * N)) ℝ)
    (P : TorusField N → Matrix (TorusSite N) (TorusSite N) ℝ)
    (y z : TorusSite N)
    (hInt : Integrable (fun p => ((J p.1 p.2)ᵀ * Q p.2 * J p.1 p.2) y z)
      (μ ⊗ₘ metric_conditionalKernel hV))
    (hP : ∀ s, P s y z = ((b : ℝ) ^ 2)⁻¹ *
      ∫ φ, ((J s φ)ᵀ * Q φ * J s φ) y z ∂conditionalLaw b V s) :
    Integrable (fun s => P s y z) μ ∧ ∫ s, P s y z ∂μ = ((b : ℝ) ^ 2)⁻¹ *
      ∫ p, ((J p.1 p.2)ᵀ * Q p.2 * J p.1 p.2) y z ∂(μ ⊗ₘ metric_conditionalKernel hV) := by
  let : IsMarkovKernel (metric_conditionalKernel hV) := metric_conditionalKernel_markov hV hprob
  have hi : Integrable (fun s => ∫ φ, ((J s φ)ᵀ * Q φ * J s φ) y z
      ∂conditionalLaw b V s) μ := by
    simpa only [Kernel.prodMkLeft_apply, Kernel.const_apply, metric_conditionalKernel_apply hV]
      using hInt.integral_compProd
  simp_rw [hP]
  refine ⟨hi.const_mul _, ?_⟩
  rw [integral_const_mul, Measure.integral_compProd hInt]
  simp only [metric_conditionalKernel_apply hV]

end Phi44.Proofs
