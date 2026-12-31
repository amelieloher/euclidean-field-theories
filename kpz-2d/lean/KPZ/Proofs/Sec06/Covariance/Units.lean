module

public import KPZ.Statements.Sec10.Defs.Covariance
import KPZ.Proofs.Closed.FoundationsFlowTransform
import KPZ.Proofs.Closed.FoundationsStationaryUnits
import KPZ.Proofs.Foundations.Flow.Stationary.Tools
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Measurable
import KPZ.Proofs.Foundations.Maps.MapNoise
import KPZ.Proofs.Foundations.Maps.SpaceTimeMaps
import KPZ.Proofs.Sec10.MeasurementReduction.StationaryCellVariance
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import KPZ.Proofs.Sec06.Contraction.Heat
import KPZ.Proofs.Common.Moments

/-! The covariance change of units in Step 1 of the proof of Lemma 6.10. -/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.CovarianceExpansion

open Foundations

/-- Spatial dilation rescales the smoothing duration and the observation point. -/
public theorem smooth_rescale {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : Plane → ℝ) (x : Plane) :
    smoothedHeight b h (a • x) = smoothedHeight (b / a ^ 2) (fun y => h (a • y)) x := by
  let e : Plane ≃ᵐ Plane := MeasurableEquiv.smul₀ a⁻¹ (inv_ne_zero ha.ne')
  have hea (y : Plane) : a • e y = y := by
    change a • a⁻¹ • y = y
    rw [smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
  let g (y : Plane) := heatKernel (b / a ^ 2) (x - y) * Real.exp (h (a • y))
  have hg (y : Plane) :
      g (e y) = a ^ 2 * (heatKernel b (a • x - y) * Real.exp (h y)) := by
    have hh := KPZ.Contraction.heat_rescale ha hb (x - e y)
    rw [smul_sub, hea] at hh
    dsimp only [g]
    rw [hea, hh, ← mul_assoc (a ^ 2), ← mul_assoc (a ^ 2) ((a ^ 2)⁻¹),
      mul_inv_cancel₀ (pow_ne_zero _ ha.ne'), one_mul]
  have hi := integral_map_equiv (μ := volume) e g
  change (∫ y, g y ∂(volume : Measure Plane).map (fun y : Plane => a⁻¹ • y)) =
    ∫ y, g (e y) at hi
  rw [Measure.map_addHaar_smul volume (inv_ne_zero ha.ne'), inv_pow, inv_inv,
    abs_of_pos (pow_pos ha _), finrank_euclideanSpace_fin, integral_smul_measure,
    ENNReal.toReal_ofReal (sq_nonneg a)] at hi
  simp only [hg, integral_const_mul, smul_eq_mul, mul_right_inj' (pow_ne_zero _ ha.ne')] at hi
  exact congrArg Real.log hi.symm

end KPZ.CovarianceExpansion
