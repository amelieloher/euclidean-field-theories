module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# The time integral of the backward heat multipliers

At a fixed nonzero frequency the limiting time-integrated bracket has
the covariance factor of paper line 5005. This computation works for
any finite collection of observation times.
-/

open Filter MeasureTheory Set
open scoped ComplexConjugate

namespace Phi44.Proofs

/-- The backward heat multiplier of an observation at time `t`,
with frequency decay rate `a`. -/
@[expose] public noncomputable def ouBackwardHeatCoeff (a t s : ℝ) : ℝ :=
  if s < t then Real.exp (-a * (t - s)) else 0

private theorem ou_backwardHeatCoeff_pair (a t u : ℝ) :
    (fun s => ouBackwardHeatCoeff a t s * ouBackwardHeatCoeff a u s) =
      (Iio (min t u)).indicator (fun s => Real.exp (-a * (t + u)) * Real.exp ((2 * a) * s)) := by
  funext s
  classical
  by_cases ht : s < t <;> by_cases hu : s < u <;>
    simp [ouBackwardHeatCoeff, mem_Iio, lt_min_iff, ht, hu]
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

/-- The two observation multipliers have an integrable product in time
and its integral is the exponential covariance divided by twice the
frequency decay rate. -/
public theorem ou_backward_heat_pair_integral {a : ℝ} (ha : 0 < a) (t u : ℝ) :
    Integrable (fun s => ouBackwardHeatCoeff a t s * ouBackwardHeatCoeff a u s) ∧
      (∫ s, ouBackwardHeatCoeff a t s * ouBackwardHeatCoeff a u s) =
        Real.exp (-a * |t - u|) / (2 * a) := by
  rw [ou_backwardHeatCoeff_pair]
  have hI : IntegrableOn (fun s => Real.exp ((2 * a) * s)) (Iio (min t u)) :=
    (integrableOn_exp_mul_Iic (by positivity) (min t u)).mono_set Iio_subset_Iic_self
  refine ⟨(integrable_indicator_iff measurableSet_Iio).mpr (hI.const_mul _), ?_⟩
  rw [integral_indicator measurableSet_Iio, integral_const_mul,
    setIntegral_congr_set Iio_ae_eq_Iic, integral_exp_mul_Iic (by positivity)]
  rw [← mul_div_assoc, ← Real.exp_add]
  congr 2
  rcases le_total t u with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring

end Phi44.Proofs
