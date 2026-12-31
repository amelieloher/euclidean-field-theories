module

public import Phi44.Proofs.P1.OU.SampledTorus
public import Phi44.Proofs.P1.OU.GeneralCellVariance
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.Floor

/-!
# Cell averages versus point samples

A weighted mean value estimate compares the Schwartz test with its
cellwise sampled version in physical space. The discrepancy has
both integral and uniform size of order R⁻¹.
-/

open Filter MeasureTheory Set Metric

namespace Phi44.Proofs

/-- The embedded lower corner of the observation cell containing the argument. -/
@[expose] public noncomputable def ouCellCorner (R : ℝ) (y : Space) : Space :=
  R⁻¹ • WithLp.toLp 2 (fun k => (floorSite R y k : ℝ))

/-- The embedded lower corner is measurable as a function of position. -/
public theorem ou_cell_corner_measurable (R : ℝ) : Measurable (ouCellCorner R) := by
  unfold ouCellCorner
  apply Measurable.const_smul _ R⁻¹
  apply (PiLp.continuous_toLp 2 _).measurable.comp
  apply Measurable.of_eval
  intro i
  exact (measurable_of_countable (fun z : ℤ => (z : ℝ))).comp (Int.measurable_floor.comp
    (continuous_const.mul (PiLp.continuous_apply 2 _ i)).measurable)

/-- In four dimensions the distance to the lower corner is at most
twice the mesh size. -/
public theorem ou_cell_corner_dist {R : ℝ} (hR : 0 < R) (y : Space) :
    ‖ouCellCorner R y - y‖ ≤ 2 / R := by
  have hc (i : Fin 4) : |(ouCellCorner R y - y) i| ≤ R⁻¹ := by
    change |R⁻¹ * (⌊R * y i⌋ : ℝ) - y i| ≤ R⁻¹
    have hh := Int.floor_le (R * y i)
    have h := Int.lt_floor_add_one (R * y i)
    rw [abs_le]
    constructor
    · have h' := mul_lt_mul_of_pos_left h (inv_pos.mpr hR)
      rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hR.ne', one_mul, mul_one] at h'
      linarith
    · have h' := mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hR.le)
      rw [← mul_assoc, inv_mul_cancel₀ hR.ne', one_mul] at h'
      linarith [inv_nonneg.mpr hR.le]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [EuclideanSpace.real_norm_sq_eq]
  calc
    _ ≤ ∑ _i : Fin 4, (R⁻¹) ^ 2 := Finset.sum_le_sum fun i _ => by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hc i) 2
    _ = _ := by norm_num [div_eq_mul_inv, mul_pow]

/-- The physical-space error has an integrable common majorant times
the mesh size. -/
public theorem ou_cell_sampling_envelope (f : SchwartzTestFn) :
    ∃ C ≥ (0 : ℝ), ∀ R ≥ (1 : ℝ), ∀ y : Space,
      |f y - f (ouCellCorner R y)| ≤ (C / R) * (1 + ‖y‖)⁻¹ ^ 6 := by
  let G := SchwartzMap.fderivCLM ℝ Space ℝ f
  let B₀ := SchwartzMap.seminorm ℝ 0 0 G
  let B₆ := SchwartzMap.seminorm ℝ 6 0 G
  let B := 2 ^ 6 * (B₀ + B₆)
  have hB₀ : 0 ≤ B₀ := apply_nonneg _ _
  have hB₆ : 0 ≤ B₆ := apply_nonneg _ _
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hG (x : Space) : (1 + ‖x‖) ^ 6 * ‖fderiv ℝ f x‖ ≤ B := by
    have h₀ : ‖fderiv ℝ f x‖ ≤ B₀ := SchwartzMap.norm_le_seminorm ℝ G x
    have h₆ : ‖x‖ ^ 6 * ‖fderiv ℝ f x‖ ≤ B₆ := by
      simpa only [B₆, norm_iteratedFDeriv_zero, G, SchwartzMap.fderivCLM_apply] using G.le_seminorm ℝ 6 0 x
    by_cases h : ‖x‖ ≤ 1
    · refine (mul_le_mul (pow_le_pow_left₀ (by positivity) (show 1 + ‖x‖ ≤ 2 by linarith) 6)
        h₀ (norm_nonneg _) (by positivity)).trans ?_
      dsimp [B]
      gcongr
      exact le_add_of_nonneg_right hB₆
    · have hx : 1 + ‖x‖ ≤ 2 * ‖x‖ := by linarith [le_of_not_ge h]
      refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hx 6) (norm_nonneg _)).trans ?_
      rw [mul_pow, mul_assoc]
      exact mul_le_mul_of_nonneg_left (h₆.trans (le_add_of_nonneg_left hB₀)) (by positivity)
  refine ⟨2 * (3 ^ 6 * B), by positivity, fun R hR y => ?_⟩
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  let S := closedBall y 2
  have hDist : ‖ouCellCorner R y - y‖ ≤ 2 / R := ou_cell_corner_dist hR₀ y
  have hcorner : ouCellCorner R y ∈ S := by
    rw [mem_closedBall, dist_eq_norm]
    exact hDist.trans (div_le_self (by norm_num) hR)
  have hy : y ∈ S := mem_closedBall_self (by norm_num)
  have hlocal (x : Space) (hx : x ∈ S) : ‖fderiv ℝ f x‖ ≤ 3 ^ 6 * B * (1 + ‖y‖)⁻¹ ^ 6 := by
    have hh : ‖x - y‖ ≤ 2 := by simpa only [mem_closedBall, dist_eq_norm] using (show x ∈ closedBall y 2 from hx)
    have hy' : ‖y‖ ≤ ‖x‖ + 2 := by
      have hh' : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := norm_le_norm_sub_add _ _
      rw [norm_sub_rev] at hh'
      linarith
    have he : 1 + ‖y‖ ≤ 3 * (1 + ‖x‖) := by linarith [norm_nonneg x]
    have h' := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) he 6) (norm_nonneg _)).trans
      (show (3 * (1 + ‖x‖)) ^ 6 * ‖fderiv ℝ f x‖ ≤ 3 ^ 6 * B by
        rw [mul_pow, mul_assoc]; exact mul_le_mul_of_nonneg_left (hG x) (by positivity))
    rw [inv_pow, ← div_eq_mul_inv]
    exact (le_div_iff₀ (by positivity)).mpr (by simpa only [mul_comm] using h')
  have hm := (convex_closedBall y (2 : ℝ)).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => f.differentiableAt (x := x)) hlocal hy hcorner
  rw [Real.norm_eq_abs, abs_sub_comm] at hm
  exact hm.trans ((mul_le_mul_of_nonneg_left hDist (by positivity)).trans_eq (by ring))

/-- The common envelope for the cell discrepancy is integrable. -/
public theorem ou_cell_sampling_kernel_integrable :
    Integrable (fun y : Space => (1 + ‖y‖)⁻¹ ^ 6) := by
  have h := integrable_one_add_norm (E := Space) (μ := volume) (r := 6)
    (by rw [finrank_euclideanSpace_fin]; norm_num)
  exact h.congr (Eventually.of_forall fun y => by
    change (1 + ‖y‖) ^ (-(6 : ℝ)) = _
    rw [Real.rpow_neg (by positivity : 0 ≤ 1 + ‖y‖), show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact (inv_pow _ _).symm)

/-- The cell coefficient of the piecewise sampled test equals the
sample weight at every site. -/
public theorem ou_cell_function_corner_eq (f : SchwartzTestFn) {R : ℝ} (hR : 0 < R) (x : Site) :
    ouCellFunctionCoef (fun y => f (ouCellCorner R y)) R x = ouSampleWeight f R x := by
  let z : Space := R⁻¹ • WithLp.toLp 2 (fun i => (x i : ℝ))
  have hm : Measurable (floorSite R) := Measurable.of_eval fun i =>
    Int.measurable_floor.comp (continuous_const.mul (PiLp.continuous_apply 2 _ i)).measurable
  have he : (∫ y in floorSite R ⁻¹' {x}, f (ouCellCorner R y)) =
      ∫ _y in floorSite R ⁻¹' {x}, f z := by
    apply setIntegral_congr_fun (hm (measurableSet_singleton x))
    intro y hy
    change floorSite R y = x at hy
    simp only [ouCellCorner, hy, z]
  rw [ouCellFunctionCoef, he, integral_const, measureReal_def, Measure.restrict_apply_univ, ou_volume_cell hR,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul, ouSampleWeight]
  change R * (R⁻¹ ^ 4 * f z) = R⁻¹ ^ 3 * f z
  field_simp [hR.ne']

end Phi44.Proofs
