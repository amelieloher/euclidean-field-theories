module

public import KPZ.Defs.Mollifier
public import KPZ.Proofs.DiskProblem.RadialInverse
import KPZ.Proofs.Sanity
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The radial potential of the disk problem

The mollifier autocorrelation has the radial symmetry, regularity, and support used
in the proof of Proposition 5.4.
-/

open MeasureTheory Set
open scoped ContDiff Convolution InnerProductSpace

namespace KPZ.DiskProblem

public noncomputable section

/-- Smoothness of the mollifier autocorrelation, by differentiating the convolution. -/
theorem contDiff_diskAutocorr (η : Mollifier) : ContDiff ℝ ∞ η.autocorr := by
  have he : (fun x : Plane => η (-x)) = (η : Plane → ℝ) := funext η.apply_neg
  have hc : HasCompactSupport (η : Plane → ℝ) :=
    HasCompactSupport.intro' (isCompact_closedBall (0 : Plane) (1 / 8))
      Metric.isClosed_closedBall fun _ hx =>
        Function.notMem_support.1 fun h => hx (η.support_subset h)
  rw [Mollifier.autocorr, he]
  exact hc.contDiff_convolution_right _ η.integrable.locallyIntegrable η.contDiff

private theorem autocorr_integral (η : Mollifier) (x : Plane) :
    η.autocorr x = ∫ t : Plane, η t * η (t - x) := by
  change (∫ t : Plane, η t * η (-(x - t))) = _
  simp only [neg_sub]

/-- Positivity of the autocorrelation integrand gives a nonnegative potential profile. -/
theorem diskAutocorr_nonneg (η : Mollifier) (x : Plane) : 0 ≤ η.autocorr x := by
  rw [autocorr_integral]
  exact integral_nonneg fun t => mul_nonneg (η.nonneg t) (η.nonneg (t - x))

/-- The autocorrelation is invariant under every orthogonal change of variables. -/
theorem diskAutocorr_radial (η : Mollifier) (x y : Plane) (h : ‖x‖ = ‖y‖) :
    η.autocorr x = η.autocorr y := by
  let R : Plane ≃ₗᵢ[ℝ] Plane := (ℝ ∙ (x - y))ᗮ.reflection
  have hR : R x = y := Submodule.reflection_sub h
  rw [autocorr_integral, autocorr_integral]
  calc
    (∫ t : Plane, η t * η (t - x)) = ∫ t : Plane, η (R t) * η (R t - y) := by
      apply integral_congr_ae
      filter_upwards with t
      rw [← hR, ← map_sub, η.radial (R t) t (R.norm_map t),
        η.radial (R (t - x)) (t - x) (R.norm_map (t - x))]
    _ = ∫ t : Plane, η t * η (t - y) :=
      R.measurePreserving.integral_comp R.toHomeomorph.measurableEmbedding
        (fun t : Plane => η t * η (t - y))

/-- The unit vector used to evaluate a radial function at its radius. -/
def diskAxis : Plane := EuclideanSpace.single 0 1

theorem norm_diskAxis : ‖diskAxis‖ = 1 := by
  simp [diskAxis]

/-- The autocorrelation restricted to the interval of radii. -/
def potentialProfile (η : Mollifier) : Profile :=
  ⟨fun r => η.autocorr ((r : ℝ) • diskAxis),
    (contDiff_diskAutocorr η).continuous.comp
      (continuous_subtype_val.smul continuous_const)⟩

theorem potentialProfile_apply (η : Mollifier) (r : Icc (0 : ℝ) 1) :
    potentialProfile η r = η.autocorr ((r : ℝ) • diskAxis) := by rfl

theorem potentialProfile_nonneg (η : Mollifier) (r : Icc (0 : ℝ) 1) :
    0 ≤ potentialProfile η r := by
  rw [potentialProfile_apply]
  exact diskAutocorr_nonneg _ _

end

/-- The rescaled pair potential is continuous. -/
public theorem pairPotential_continuous (η : Mollifier) (d v : ℝ) :
    Continuous (pairPotential η d v) := by
  unfold pairPotential rescale
  exact continuous_const.mul (continuous_const.mul
    ((contDiff_diskAutocorr η).continuous.comp (continuous_const_smul d⁻¹)))

end KPZ.DiskProblem
