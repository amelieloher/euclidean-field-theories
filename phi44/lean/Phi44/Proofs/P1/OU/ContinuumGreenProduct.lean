module

public import Phi44.Statements.Foundations.P1b.Dynamics
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# Absolute integrability of the free-field Green pairing

The singularity is integrable near zero in dimension four. Outside
the unit ball the Green kernel is bounded. Schwartz decay in the
two test variables then justifies Fubini.
-/

open Filter MeasureTheory Set Metric

namespace Phi44.Proofs

private noncomputable def ouGreenNearFour (x : Space) : ℝ :=
  (ball 0 1).indicator (fun z => (‖z‖ ^ 2)⁻¹) x

private theorem ou_green_near_four_integrable : Integrable ouGreenNearFour := by
  have hd : Module.finrank ℝ Space = 4 := by simp [Space]
  have hi : IntegrableOn (fun z : Space => (‖z‖ ^ 2)⁻¹) (ball 0 1) := by
    refine integrableOn_ball_of_norm_le_rpow (μ := volume) (C := 1) (α := 2)
      (by rw [hd]; norm_num) (by rw [hd]; norm_num) ?_ (by fun_prop)
    filter_upwards with z
    rw [one_mul, Real.rpow_neg (norm_nonneg _), Real.rpow_two, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
  exact hi.integrable_indicator measurableSet_ball

private theorem ou_green_near_four_nonneg (x : Space) : 0 ≤ ouGreenNearFour x := by
  apply indicator_nonneg
  intro z _
  positivity

/-- The covariance integrand belongs to L¹ on the product of the
two spatial variables. -/
public theorem ou_free_field_green_product_integrable
    (hCov : FreeFieldCovarianceIntegrable.Stmt) (f h : SchwartzTestFn) :
    Integrable (fun z : Space × Space => f z.1 * h z.2 / (4 * Real.pi ^ 2 * ‖z.1 - z.2‖ ^ 2))
      ((volume : Measure Space).prod volume) := by
  let G := fun z : Space × Space => f z.1 * h z.2 / (4 * Real.pi ^ 2 * ‖z.1 - z.2‖ ^ 2)
  let A := SchwartzMap.seminorm ℝ 0 0 h
  let B := (4 * Real.pi ^ 2)⁻¹
  let C := B * (A * (∫ y, ouGreenNearFour y) + ∫ y, |h y|)
  have hA : 0 ≤ A := apply_nonneg _ _
  have hB : 0 ≤ B := by positivity
  have hC : 0 ≤ C :=
    mul_nonneg hB (add_nonneg (mul_nonneg hA (integral_nonneg ou_green_near_four_nonneg))
      (integral_nonneg fun _ => abs_nonneg _))
  have hG : Measurable G := by unfold G; fun_prop
  refine (integrable_prod_iff hG.aestronglyMeasurable).mpr ⟨Eventually.of_forall (hCov f h).1, ?_⟩
  have hOuter : Integrable (fun x => C * |f x|) := (f.integrable (μ := volume)).abs.const_mul C
  refine hOuter.mono' hG.aestronglyMeasurable.norm.integral_prod_right' ?_
  refine Eventually.of_forall fun x => ?_
  have hN : Integrable (fun y => ouGreenNearFour (x - y)) := by
    have hh := (measurePreserving_add_left (volume : Measure Space) x).integrable_comp_of_integrable
      ou_green_near_four_integrable
    have hNeg := (LinearIsometryEquiv.neg ℝ (E := Space)).measurePreserving.integrable_comp_of_integrable hh
    change Integrable (fun y : Space => ouGreenNearFour (x + -y)) (volume : Measure Space) at hNeg
    simpa only [sub_eq_add_neg] using hNeg
  have hI : Integrable (fun y => (B * |f x|) * (A * ouGreenNearFour (x - y) + |h y|)) :=
    ((hN.const_mul A).add (h.integrable (μ := volume)).abs).const_mul _
  have hle (y : Space) : ‖G (x, y)‖ ≤ (B * |f x|) * (A * ouGreenNearFour (x - y) + |h y|) := by
    have hh : |h y| ≤ A := by simpa only [Real.norm_eq_abs] using h.norm_le_seminorm ℝ y
    have hh' : |h y| * (‖x - y‖ ^ 2)⁻¹ ≤ A * ouGreenNearFour (x - y) + |h y| := by
      by_cases hy : x - y ∈ ball (0 : Space) 1
      · rw [ouGreenNearFour, indicator_of_mem hy]
        exact (mul_le_mul_of_nonneg_right hh (by positivity)).trans (le_add_of_nonneg_right (abs_nonneg _))
      · rw [ouGreenNearFour, indicator_of_notMem hy, mul_zero, zero_add]
        have hnorm : 1 ≤ ‖x - y‖ := by simpa only [mem_ball, dist_zero_right, not_lt] using hy
        exact mul_le_of_le_one_right (abs_nonneg _) (inv_le_one_of_one_le₀ (one_le_pow₀ hnorm))
    have he : ‖G (x, y)‖ = B * |f x| * (|h y| * (‖x - y‖ ^ 2)⁻¹) := by
      simp only [G, B, Real.norm_eq_abs, div_eq_mul_inv, abs_mul, abs_inv, abs_of_nonneg (sq_nonneg Real.pi), abs_of_nonneg (sq_nonneg ‖x - y‖), mul_inv]
      ring
    rw [he]
    exact mul_le_mul_of_nonneg_left hh' (mul_nonneg hB (abs_nonneg _))
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  refine (integral_mono ((hCov f h).1 x).norm hI hle).trans_eq ?_
  rw [integral_const_mul, integral_add (hN.const_mul A) (h.integrable (μ := volume)).abs, integral_const_mul]
  have ht : (∫ y, ouGreenNearFour (x - y)) = ∫ y, ouGreenNearFour y := by
    let neg := LinearIsometryEquiv.neg ℝ (E := Space)
    have hneg := neg.measurePreserving.integral_comp neg.toHomeomorph.measurableEmbedding
      (fun z : Space => ouGreenNearFour (x + z))
    change (∫ y : Space, ouGreenNearFour (x + -y)) = ∫ y : Space, ouGreenNearFour (x + y) at hneg
    simpa only [sub_eq_add_neg, integral_add_left_eq_self] using hneg
  rw [ht]
  unfold C
  ring

end Phi44.Proofs
