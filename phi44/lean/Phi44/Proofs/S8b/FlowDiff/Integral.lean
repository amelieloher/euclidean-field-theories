module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
Differentiation of parameter-dependent integrals with a common integrable
majorant for the Fréchet derivatives. This supplies the joint continuity
of the integrated derivative required for the Gaussian averages.
-/

open Filter MeasureTheory Set
open scoped Topology

namespace Phi44.Proofs

/-- An integrable family with continuous pointwise parameter derivatives and
an integrable bound on their norms can be integrated in the parameter
derivative. The integral is jointly continuously differentiable. -/
public theorem flowDiff_contDiffAt_integral
    {P X : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [MeasurableSpace X]
    {μ : Measure X} {U : Set P} (hU : IsOpen U) {F : P → X → ℝ}
    {D : P → X → P →L[ℝ] ℝ} {B : X → ℝ} (hB : Integrable B μ)
    (hi : ∀ p ∈ U, Integrable (F p) μ)
    (hm : ∀ p ∈ U, AEStronglyMeasurable (D p) μ)
    (hle : ∀ᵐ x ∂μ, ∀ p ∈ U, ‖D p x‖ ≤ B x)
    (hd : ∀ᵐ x ∂μ, ∀ p ∈ U, HasFDerivAt (F · x) (D p x) p)
    (hc : ∀ᵐ x ∂μ, ContinuousOn (D · x) U)
    {p : P} (hp : p ∈ U) :
    ContDiffAt ℝ 1 (fun q => ∫ x, F q x ∂μ) p ∧
      HasFDerivAt (fun q => ∫ x, F q x ∂μ) (∫ x, D p x ∂μ) p := by
  have hDeriv (q : P) (hq : q ∈ U) :
      HasFDerivAt (fun r => ∫ x, F r x ∂μ) (∫ x, D q x ∂μ) q := by
    have hu := hU.mem_nhds hq
    exact hasFDerivAt_integral_of_dominated_of_fderiv_le hu
      (Filter.mem_of_superset hu (fun r hr => (hi r hr).aestronglyMeasurable))
      (hi q hq) (hm q hq) hle hB hd
  refine ⟨contDiffAt_one_iff.mpr ⟨fun q => ∫ x, D q x ∂μ, U, hU.mem_nhds hp, ?_, hDeriv⟩,
    hDeriv p hp⟩
  exact continuousOn_of_dominated hm (fun q hq => hle.mono fun _ hx => hx q hq) hB hc

end Phi44.Proofs
