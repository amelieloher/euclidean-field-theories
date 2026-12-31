module

public import Phi44Eps.Defs.S9.Chain
public import Phi44Eps.Proofs.S9.Size.Assembly
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# One observation of a chain

A chain of observations (e.src.obs, `paper/phi44eps.tex`, line 2956) at one length `r`, in the form `IsObservationAt` (`isObservationAt_of`). Also: the mean of a law that is invariant under the change of all signs is zero.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.ObsSize

variable {X : Type} [AddCommGroup X] [Countable X] {p : ℝ → X → ℝ} {ε r : ℝ} {κ : Measure ℝ} {G : X → ℝ} {μ μ₀ : Measure (X → ℝ)} {h : X → ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {φ : Ω → X → ℝ}
  {H : ℝ → Ω → X → ℝ} {R : ℝ≥0∞} {D : ℝ → X → X → ℝ}

theorem isObservationAt_of (hC : IsObservations R D μ h φ H P) (hr : r ∈ chainLengths R) (hκ : IsFiniteMeasure κ) (ht : ∀ᵐ t ∂κ, r ^ 2 ≤ t) (hm : κ.real Set.univ ≤ 1 * r ^ (-alphaExp ε))
    (hD : ∀ x y, D r x y = mix κ p 0 (x - y)) (hG : ∀ x, 0 ≤ G x) (hμ : HasExpMoments μ) (hsub : SubgaussianBy μ μ₀) (hpair : ∀ x y, pairMoment μ₀ x y ≤ G (x - y)) :
    IsObservationAt p ε r κ G μ μ₀ h P φ (obsNoise D (fun _ => h) φ H r) (H r) where
  finite := hκ
  times := ht
  mass := hm
  cov_nonneg := hG
  moments := hμ
  subgaussian := hsub
  pair := hpair
  probability := hC.isProbabilityMeasure
  measurable_field := hC.measurable_field
  law := hC.field_law
  measurable_noise := Measurable.of_eval fun x => (((measurable_pi_apply x).comp (hC.measurable_obs r hr)).sub measurable_const).sub
    (Measurable.tsum fun y => ((measurable_pi_apply y).comp hC.measurable_field).const_mul _)
  indep := hC.indep.comp (φ := id) (ψ := fun q : chainLengths R → X → ℝ => q ⟨r, hr⟩) measurable_id (measurable_pi_apply _)
  gaussian := hC.noise.gaussian.comp_right fun x : X => ((⟨r, hr⟩ : chainLengths R), x)
  mean_zero := hC.noise.mean_zero r hr
  covariance x y := by
    have h1 := hC.noise.covariance r hr r hr x y
    rwa [max_self, hD] at h1
  measurable_obs := hC.measurable_obs r hr
  eq ω x := by
    have h1 := obs_eq D h φ H r ω x
    simpa only [hD] using h1

omit [AddCommGroup X] [Countable X] in
/-- The mean of a law that is invariant under the change of all signs. -/
theorem fieldMean_eq_zero (hμ : μ.map (fun φ => -φ) = μ) (x : X) : fieldMean μ x = 0 := by
  have h1 : ∫ φ : X → ℝ, φ x ∂(μ.map fun φ => -φ) = ∫ φ, -(φ x) ∂μ := integral_map (by fun_prop) (measurable_pi_apply x).aestronglyMeasurable
  rw [hμ, integral_neg] at h1
  unfold fieldMean
  linarith

end Phi44Eps.Proofs.ObsSize
