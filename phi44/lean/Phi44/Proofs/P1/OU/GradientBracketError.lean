module

public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# Passing a spatial gradient comparison to the squared bracket

The L² gradient errors in paper lines 4965 and 4971 control the L¹
error of the bracket whenever the two gradient energies are bounded.
-/

open Filter MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] {μ : Measure Ω}

private theorem ou_integral_mul_norm_field_le (u v : Ω → E) (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    (∫ x, ‖u x‖ * ‖v x‖ ∂μ) ≤ lpNorm u 2 μ * lpNorm v 2 μ := by
  have hpq : (2 : ℝ).HolderConjugate 2 := Real.HolderConjugate.two_two
  have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) := by norm_num
  have he := integral_mul_norm_le_Lp_mul_Lq hpq (h2 ▸ hu) (h2 ▸ hv)
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hu.aestronglyMeasurable,
    lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hv.aestronglyMeasurable]
  simpa only [ENNReal.toReal_ofNat, one_div] using he

/-- The L¹ difference of squared gradient magnitudes is controlled by
the L² distance times the sum of the L² norms. -/
public theorem ou_gradient_bracket_L1_le {u v : Ω → E} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    (∫ x, |‖u x‖ ^ 2 - ‖v x‖ ^ 2| ∂μ) ≤
      lpNorm (u - v) 2 μ * (lpNorm u 2 μ + lpNorm v 2 μ) := by
  have hU₂ : Integrable (fun x => ‖u x‖ ^ 2) μ := by
    simp only [pow_two]
    change Integrable ((fun x => ‖u x‖) * fun x => ‖u x‖) μ
    exact hu.norm.integrable_mul hu.norm
  have hV₂ : Integrable (fun x => ‖v x‖ ^ 2) μ := by
    simp only [pow_two]
    change Integrable ((fun x => ‖v x‖) * fun x => ‖v x‖) μ
    exact hv.norm.integrable_mul hv.norm
  have hIu := (hu.sub hv).norm.integrable_mul hu.norm
  have hIv := (hu.sub hv).norm.integrable_mul hv.norm
  calc
    _ ≤ ∫ x, ‖u x - v x‖ * ‖u x‖ + ‖u x - v x‖ * ‖v x‖ ∂μ := by
      refine integral_mono (hU₂.sub hV₂).abs (hIu.add hIv) fun x => ?_
      rw [← mul_add, show ‖u x‖ ^ 2 - ‖v x‖ ^ 2 = (‖u x‖ - ‖v x‖) * (‖u x‖ + ‖v x‖) by ring,
        abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le _ _) (by positivity)
    _ = (∫ x, ‖u x - v x‖ * ‖u x‖ ∂μ) + ∫ x, ‖u x - v x‖ * ‖v x‖ ∂μ :=
      integral_add hIu hIv
    _ ≤ _ := by
      rw [mul_add]
      exact add_le_add (ou_integral_mul_norm_field_le (u - v) u (hu.sub hv) hu)
        (ou_integral_mul_norm_field_le (u - v) v (hu.sub hv) hv)

private theorem ou_energy_sqrt_eq_lpNorm {u : Ω → E} (hu : MemLp u 2 μ) :
    lpNorm u 2 μ = Real.sqrt (∫ x, ‖u x‖ ^ 2 ∂μ) := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hu.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, ← one_div (2 : ℝ), ← Real.sqrt_eq_rpow]

/-- The spatial-component form of the bracket comparison used for the
finite torus gradients. -/
public theorem ou_gradient_field_bracket_L1_le {κ : Type*} [Fintype κ]
    (U V : Ω → κ → ℂ) (hU : ∀ i, MemLp (fun φ => U φ i) 2 μ)
    (hV : ∀ i, MemLp (fun φ => V φ i) 2 μ) :
    (∫ φ, |(∑ i, ‖U φ i‖ ^ 2) - ∑ i, ‖V φ i‖ ^ 2| ∂μ) ≤
      Real.sqrt (∫ φ, ∑ i, ‖U φ i - V φ i‖ ^ 2 ∂μ) *
        (Real.sqrt (∫ φ, ∑ i, ‖U φ i‖ ^ 2 ∂μ) + Real.sqrt (∫ φ, ∑ i, ‖V φ i‖ ^ 2 ∂μ)) := by
  let u := fun φ => (WithLp.toLp 2 (U φ) : EuclideanSpace ℂ κ)
  let v := fun φ => (WithLp.toLp 2 (V φ) : EuclideanSpace ℂ κ)
  have hu : MemLp u 2 μ := MemLp.of_eval_piLp hU
  have hv : MemLp v 2 μ := MemLp.of_eval_piLp hV
  have h := ou_gradient_bracket_L1_le hu hv
  rw [ou_energy_sqrt_eq_lpNorm hu, ou_energy_sqrt_eq_lpNorm hv, ou_energy_sqrt_eq_lpNorm (hu.sub hv)] at h
  simp only [EuclideanSpace.norm_sq_eq, u, v, Pi.sub_apply, PiLp.sub_apply] at h
  exact h

end Phi44.Proofs
