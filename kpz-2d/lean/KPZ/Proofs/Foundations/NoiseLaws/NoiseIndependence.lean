module

public import KPZ.Statements.Foundations.Noise
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence

/-!
# Independence of the noise on disjoint regions

Proof of the background statement `KPZ.Foundations.NoiseIndependence.Stmt`
(Section 8.2, Section 8.5).

Test functions that vanish off two almost disjoint regions are orthogonal in `L²`, so the
corresponding values of the noise are uncorrelated. Uncorrelated families of one Gaussian process
are independent, and `noiseSigma ξ S` is the σ-algebra of the family of the test functions that
vanish off `S`. No measurability of the regions is used.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace

namespace KPZ.Foundations

/-- Test functions that vanish off two almost disjoint regions are orthogonal. -/
private theorem inner_eq_zero_of_regions {l : ℝ≥0∞} {S T : Set (ℝ × Plane)} (h h' : NoiseSpace l)
    (hST : spaceTimeMeasure l (S ∩ T) = 0)
    (hS : ∀ᵐ p ∂spaceTimeMeasure l, p ∉ S → h p = 0)
    (hT : ∀ᵐ p ∂spaceTimeMeasure l, p ∉ T → h' p = 0) : ⟪h, h'⟫_ℝ = 0 := by
  rw [L2.inner_def]
  refine integral_eq_zero_of_ae ?_
  have h0 : ∀ᵐ p ∂spaceTimeMeasure l, p ∉ S ∩ T := measure_eq_zero_iff_ae_notMem.1 hST
  filter_upwards [hS, hT, h0] with p h1 h2 h3
  by_cases hp : p ∈ S
  · simp [h2 fun hp' => h3 ⟨hp, hp'⟩]
  · simp [h1 hp]

/-- **Independence of the noise on disjoint regions.** The σ-algebras of the noise in pairwise
almost disjoint regions of space-time are independent. -/
theorem noiseIndependence : KPZ.Foundations.NoiseIndependence.Stmt := by
  intro l Ω _ P _ ξ hξ ι S hS
  let T : ι → Type := fun i =>
    {h : NoiseSpace l // ∀ᵐ p ∂spaceTimeMeasure l, p ∉ S i → h p = 0}
  have hm : ∀ h, Measurable (ξ h) := fun h => hξ.measurable_uncurry.of_uncurry_left
  have key : iIndepFun (fun i ω (s : T i) => ξ s.1 ω) P := by
    refine IsGaussianProcess.iIndepFun_of_covariance_eq_zero (X := fun i (s : T i) => ξ s.1)
      (hξ.isGaussianProcess.comp_right fun p : (i : ι) × T i => p.2.1)
      (fun i s => (hm _).aemeasurable) fun i j hij s s' => ?_
    rw [covariance_eq_sub (hξ.isGaussianProcess.hasGaussianLaw_eval _).memLp_two
      (hξ.isGaussianProcess.hasGaussianLaw_eval _).memLp_two]
    simp only [hξ.integral_eq_zero, mul_zero, sub_zero, Pi.mul_apply, hξ.integral_mul]
    exact inner_eq_zero_of_regions _ _ (hS hij) s.2 s'.2
  have h := key.iIndep
  convert h using 2 with i
  simp only [noiseSigma, MeasurableSpace.pi, MeasurableSpace.comap_iSup,
    MeasurableSpace.comap_comp, T, iSup_subtype]
  rfl

end KPZ.Foundations
