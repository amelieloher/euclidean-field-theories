module

public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Replacing a bracket by its local approximation

Squaring is locally Lipschitz from `L²` into `L¹`. Centering an
integrable real observable costs at most twice its original `L¹` error.
These estimates apply to the replacements in paper lines 4971 and 4985.
-/

open Filter MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private theorem ou_integral_mul_norm_le (f k : Ω → ℂ) (hf : MemLp f 2 μ) (hk : MemLp k 2 μ) :
    (∫ x, ‖f x‖ * ‖k x‖ ∂μ) ≤ lpNorm f 2 μ * lpNorm k 2 μ := by
  have hpq : (2 : ℝ).HolderConjugate 2 := by norm_num [Real.holderConjugate_iff]
  have h2 : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  have he := integral_mul_norm_le_Lp_mul_Lq hpq (h2 ▸ hf) (h2 ▸ hk)
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hf.aestronglyMeasurable,
    lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hk.aestronglyMeasurable]
  simpa only [ENNReal.toReal_ofNat, one_div] using he

/-- An `L²` error at most `ε` and an original norm at most one give an
`L¹` squared-modulus error at most `ε(2 + ε)`. -/
public theorem ou_bracket_sq_replacement {u v : Ω → ℂ} (hu : MemLp u 2 μ)
    (hv : MemLp v 2 μ) {ε : ℝ} (hε : 0 ≤ ε)
    (hU : lpNorm u 2 μ ≤ 1) (hUV : lpNorm (u - v) 2 μ ≤ ε) :
    (∫ x, |‖u x‖ ^ 2 - ‖v x‖ ^ 2| ∂μ) ≤ ε * (2 + ε) := by
  have hV : lpNorm v 2 μ ≤ 1 + ε := by
    exact (lpNorm_le_lpNorm_add_lpNorm_sub hu (by norm_num)).trans (add_le_add hU hUV)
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
    _ ≤ lpNorm (u - v) 2 μ * (lpNorm u 2 μ + lpNorm v 2 μ) := by
      rw [mul_add]
      exact add_le_add (ou_integral_mul_norm_le (u - v) u (hu.sub hv) hu)
        (ou_integral_mul_norm_le (u - v) v (hu.sub hv) hv)
    _ ≤ ε * (2 + ε) := by
      exact mul_le_mul hUV ((add_le_add hU hV).trans_eq (by ring)) (add_nonneg lpNorm_nonneg lpNorm_nonneg)
        hε

/-- Centering a pair of observables at their own means at most doubles the
mean absolute error, under a probability measure. -/
public theorem ou_centered_L1_le [IsProbabilityMeasure μ] {X Y : Ω → ℝ}
    (hX : Integrable X μ) (hY : Integrable Y μ) :
    (∫ x, |X x - ∫ y, X y ∂μ| ∂μ) ≤
      (∫ x, |Y x - ∫ y, Y y ∂μ| ∂μ) + 2 * ∫ x, |X x - Y x| ∂μ := by
  let a := ∫ y, X y ∂μ
  let b := ∫ y, Y y ∂μ
  have hab : |a - b| ≤ ∫ x, |X x - Y x| ∂μ := by
    rw [← integral_sub hX hY]
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun x => X x - Y x)
  have hY' : Integrable (fun x => |Y x - b|) μ := (hY.sub (integrable_const b)).abs
  have hXY : Integrable (fun x => |X x - Y x|) μ := (hX.sub hY).abs
  change (∫ x, |X x - a| ∂μ) ≤ (∫ x, |Y x - b| ∂μ) + 2 * ∫ x, |X x - Y x| ∂μ
  calc
    _ ≤ ∫ x, (|Y x - b| + |X x - Y x|) + |a - b| ∂μ := by
      refine integral_mono (hX.sub (integrable_const a)).abs ((hY'.add hXY).add (integrable_const _))
        fun x => ?_
      rw [show X x - a = (Y x - b) + (X x - Y x) + (b - a) by ring]
      exact (abs_add_le ..).trans (add_le_add (abs_add_le _ _) (abs_sub_comm b a).le)
    _ = (∫ x, |Y x - b| ∂μ) + (∫ x, |X x - Y x| ∂μ) + |a - b| := by
      have hBoth : Integrable (fun x => |Y x - b| + |X x - Y x|) μ := hY'.add hXY
      rw [integral_add hBoth (integrable_const _), integral_add hY' hXY]
      simp
    _ ≤ _ := by linarith only [hab]

end Phi44.Proofs
