module

public import Phi44.Proofs.S12.Metric.MeanIntegration
public import Phi44.Proofs.S12.Metric.Induction


/-!
# Decay of the actual coarse mean

The joint-law moment estimate of Step 6 is an estimate on the
coarse level law after the conditional equation of e.transport
is integrated over the coarse field.
-/

open Filter MeasureTheory ProbabilityTheory Matrix Finset Real
open scoped Matrix

namespace Phi44.Proofs

variable {b N : ℕ} [NeZero b] [NeZero N]
variable {μ : Measure (TorusField N)} [IsProbabilityMeasure μ]
variable {ν : Measure (TorusField (b * N))}
variable {V : TorusField (b * N) → ℝ} (hVm : Measurable V)

/-- The fast decay of the coarse mean, using the already established
first absolute moment of each fine entry. -/
public theorem metric_joint_mean_entry_decay {r c A B : ℝ} (hr : 0 < r)
    (hc : 2 * r ≤ c) (hb : 8 ≤ (b : ℝ)) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hprob : ∀ s, IsProbabilityMeasure (conditionalLaw b V s))
    (hν : (μ ⊗ₘ metric_conditionalKernel hVm).map Prod.snd = ν)
    (Q : TorusField (b * N) → Matrix (TorusSite (b * N)) (TorusSite (b * N)) ℝ)
    (Qnext : TorusField N → Matrix (TorusSite N) (TorusSite N) ℝ)
    (J : TorusField N → TorusField (b * N) → Matrix (TorusSite (b * N)) (TorusSite N) ℝ)
    (hJm : ∀ x y, AEStronglyMeasurable (fun p => J p.1 p.2 x y) (μ ⊗ₘ metric_conditionalKernel hVm))
    (hJ : ∀ s φ x y, |J s φ x y| ≤ A * exp (-c * torusDist x (scaleSite b y) / b))
    (hQ : ∀ x u, Integrable (fun φ => Q φ x u) ν ∧
      ∫ φ, |Q φ x u| ∂ν ≤ B * exp (-(r / 4) * torusDist x u))
    (hQnext : ∀ s y z, Qnext s y z = ((b : ℝ) ^ 2)⁻¹ *
      ∫ φ, ((J s φ)ᵀ * Q φ * J s φ) y z ∂conditionalLaw b V s)
    (y z : TorusSite N) :
    Integrable (fun φ => Qnext φ y z) μ ∧ |metric_mean_form μ Qnext y z| ≤
      (((b : ℝ) ^ 2)⁻¹ * A ^ 2 * (coerciveExpMass (c / (2 * b)) * coerciveExpMass (r / 8))) *
        B * exp (-(r / 2) * torusDist y z) := by
  let τ := μ ⊗ₘ metric_conditionalKernel hVm
  let : IsMarkovKernel (metric_conditionalKernel hVm) := metric_conditionalKernel_markov hVm hprob
  have hQ' (x u) : Integrable (fun p => Q p.2 x u) τ ∧
      ∫ p, |Q p.2 x u| ∂τ ≤ B * exp (-(r / 4) * torusDist x u) := by
    have hi := (hQ x u).1
    rw [← hν] at hi
    have h := integral_map (μ := τ) measurable_snd.aemeasurable hi.abs.aestronglyMeasurable
    rw [hν] at h
    exact ⟨(integrable_map_measure hi.aestronglyMeasurable measurable_snd.aemeasurable).mp hi,
      h.symm.trans_le (hQ x u).2⟩
  have h := metric_mean_entry_decay (μ := τ) hr hc hb hA hB
    (fun p => Q p.2) (fun p => J p.1 p.2) hQ' hJm (fun p => hJ p.1 p.2) y z
  have he := metric_joint_mean_transport hVm hprob J Q Qnext y z h.1 (fun s => hQnext s y z)
  refine ⟨he.1, ?_⟩
  change |∫ s, Qnext s y z ∂μ| ≤ _
  rw [he.2]
  exact h.2

end Phi44.Proofs
