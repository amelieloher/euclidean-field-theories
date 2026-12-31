module

public import Phi44.Proofs.P1.OU.CellSums
import Phi44.Proofs.P1.OU.GreenScaling
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Uniform Green energy of the cell weights

This proves the uniform bound needed in paper line 4940 by estimating the
rescaled Green kernel in physical space. The near part is locally integrable in
dimension four. The far part is bounded and the Schwartz test is integrable.
-/

open Filter MeasureTheory Set Metric

namespace Phi44.Proofs

private noncomputable def ou_nearKernel (w : Space) : ℝ :=
  (ball (0 : Space) 1).indicator (fun z => (‖z‖ ^ 2)⁻¹) w

private theorem ou_nearKernel_nonneg (w : Space) : 0 ≤ ou_nearKernel w := by
  apply indicator_nonneg
  intro z _
  positivity

private theorem ou_nearKernel_integrable : Integrable ou_nearKernel := by
  have hd : Module.finrank ℝ Space = 4 := by simp [Space]
  have hi : IntegrableOn (fun z : Space => (‖z‖ ^ 2)⁻¹) (ball 0 1) := by
    refine integrableOn_ball_of_norm_le_rpow (μ := volume) (C := 1) (α := 2)
      (by rw [hd]; norm_num) (by rw [hd]; norm_num) ?_ (by fun_prop)
    filter_upwards with z
    rw [one_mul, Real.rpow_neg (norm_nonneg _), Real.rpow_two, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
  exact hi.integrable_indicator measurableSet_ball

private theorem ou_kernel_integral_bound (f : SchwartzTestFn) :
    ∃ D ≥ (0 : ℝ), ∀ u : Space,
      Integrable (fun v : Space => |f v| / ‖v - u‖ ^ 2) ∧
        (∫ v : Space, |f v| / ‖v - u‖ ^ 2) ≤ D := by
  let A := SchwartzMap.seminorm ℝ 0 0 f
  have hA : 0 ≤ A := apply_nonneg _ _
  have hb (v : Space) : |f v| ≤ A := by simpa only [Real.norm_eq_abs] using SchwartzMap.norm_le_seminorm ℝ f v
  have hfi : Integrable (fun v : Space => |f v|) := f.integrable.abs
  refine ⟨A * (∫ w : Space, ou_nearKernel w) + ∫ v : Space, |f v|,
    add_nonneg (mul_nonneg hA (integral_nonneg ou_nearKernel_nonneg))
      (integral_nonneg fun v => abs_nonneg (f v)), fun u => ?_⟩
  have hc : Integrable (fun v : Space => ou_nearKernel (v - u)) := by
    simpa only [Function.comp_def, sub_eq_add_neg] using
      (measurePreserving_add_right volume (-u)).integrable_comp_of_integrable ou_nearKernel_integrable
  have hi : Integrable (fun v : Space => A * ou_nearKernel (v - u) + |f v|) :=
    (hc.const_mul A).add hfi
  have hpt (v : Space) : |f v| / ‖v - u‖ ^ 2 ≤ A * ou_nearKernel (v - u) + |f v| := by
    by_cases hw : v - u ∈ ball (0 : Space) 1
    · rw [ou_nearKernel, indicator_of_mem hw, div_eq_mul_inv]
      exact (mul_le_mul_of_nonneg_right (hb v) (by positivity)).trans (le_add_of_nonneg_right (abs_nonneg _))
    · have hnorm : 1 ≤ ‖v - u‖ := by simpa only [mem_ball, dist_zero_right, not_lt] using hw
      rw [ou_nearKernel, indicator_of_notMem hw, mul_zero, zero_add]
      exact div_le_self (abs_nonneg _) (by nlinarith only [hnorm, sq_nonneg (‖v - u‖ - 1)])
  have hK : Integrable (fun v : Space => |f v| / ‖v - u‖ ^ 2) := by
    have hden : Continuous (fun v : Space => ‖v - u‖ ^ 2) := by fun_prop
    apply hi.mono' (f.continuous.abs.measurable.div hden.measurable).aestronglyMeasurable
    exact Eventually.of_forall fun v => by
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (abs_nonneg _) (sq_nonneg _))]
      exact hpt v
  refine ⟨hK, (integral_mono hK hi hpt).trans_eq ?_⟩
  rw [integral_add (hc.const_mul A) hfi, integral_const_mul]
  simp only [sub_eq_add_neg, integral_add_right_eq_self]

private theorem ou_green_abs_cell_sum_le {R B D : ℝ} (f : SchwartzTestFn) (F : Finset Site)
    (hB : 0 ≤ B)
    (hgreen : ∀ u v : Space, u ≠ v →
      R ^ 2 * |latticeGreen (floorSite R v - floorSite R u)| ≤ B / ‖v - u‖ ^ 2)
    (hK : ∀ u : Space, Integrable (fun v : Space => |f v| / ‖v - u‖ ^ 2) ∧
      (∫ v : Space, |f v| / ‖v - u‖ ^ 2) ≤ D)
    (x : Site) (u : Space) (hu : floorSite R u = x) :
    (∑ y ∈ F, R ^ 2 * |latticeGreen (y - x)| * ∫ v in floorSite R ⁻¹' {y}, |f v|) ≤ B * D := by
  let S := fun y : Site => floorSite R ⁻¹' {y}
  let K := fun v : Space => B * (|f v| / ‖v - u‖ ^ 2)
  have hi : Integrable K := (hK u).1.const_mul B
  have hm : Measurable (floorSite R) := Measurable.of_eval fun i =>
    Int.measurable_floor.comp (continuous_const.mul (PiLp.continuous_apply 2 _ i)).measurable
  have hSm (y : Site) : MeasurableSet (S y) := hm (measurableSet_singleton y)
  have hd {y z : Site} (hyz : y ≠ z) : Disjoint (S y) (S z) :=
    Set.disjoint_left.mpr fun _ hy hz => hyz (hy.symm.trans hz)
  have hfy : Integrable (fun v : Space => |f v|) := f.integrable.abs
  calc
    _ ≤ ∑ y ∈ F, ∫ v in S y, K v := by
      refine Finset.sum_le_sum fun y _ => ?_
      rw [← integral_const_mul]
      apply integral_mono_ae (hfy.integrableOn.const_mul _) hi.integrableOn
      filter_upwards [self_mem_ae_restrict (hSm y), ae_restrict_of_ae (volume.ae_ne u)] with v hv hne
      have hv' : floorSite R v = y := hv
      have hp := hgreen u v hne.symm
      rw [hu, hv'] at hp
      dsimp only [K]
      have h := mul_le_mul_of_nonneg_right hp (abs_nonneg (f v))
      rw [div_mul_eq_mul_div, mul_comm B, mul_div_assoc] at h
      convert h using 1
      ring
    _ = ∫ v in ⋃ y ∈ F, S y, K v := by
      symm
      exact integral_biUnion_finset F (fun y _ => hSm y) (fun _ _ _ _ hne => hd hne)
        (fun _ _ => hi.integrableOn)
    _ ≤ ∫ v, K v := setIntegral_le_integral hi (Eventually.of_forall fun v => by dsimp [K]; positivity)
    _ ≤ _ := by
      dsimp only [K]
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hK u).2 hB

/-- The Green quadratic form of any finite truncation of the cell weights is
uniformly bounded in the scaling parameter and the truncation. -/
public theorem ou_cellCoef_green_bound (f : SchwartzTestFn) :
    ∃ C ≥ (0 : ℝ), ∀ (R : ℝ), 0 < R → ∀ F : Finset Site,
      ∑ x ∈ F, ∑ y ∈ F, ouCellCoef f R x * ouCellCoef f R y * latticeGreen (y - x) ≤ C := by
  obtain ⟨B, hB, hgreen⟩ := ou_rescaled_green_le
  obtain ⟨D, hD, hK⟩ := ou_kernel_integral_bound f
  have hBD := mul_nonneg hB.le hD
  have hf : Integrable (fun u : Space => |f u|) := f.integrable.abs
  refine ⟨(B * D) * ∫ u : Space, |f u|,
    mul_nonneg hBD (integral_nonneg fun u => abs_nonneg (f u)), fun R hR F => ?_⟩
  let S := fun x : Site => floorSite R ⁻¹' {x}
  let m := fun x => ∫ u in S x, |f u|
  let V := fun x => ∑ y ∈ F, R ^ 2 * |latticeGreen (y - x)| * m y
  have hm : Measurable (floorSite R) := Measurable.of_eval fun i =>
    Int.measurable_floor.comp (continuous_const.mul (PiLp.continuous_apply 2 _ i)).measurable
  have hSm (x : Site) : MeasurableSet (S x) := hm (measurableSet_singleton x)
  have hmn (x : Site) : 0 ≤ m x := integral_nonneg fun u => abs_nonneg (f u)
  have hcoef (x : Site) : |ouCellCoef f R x| ≤ R * m x := by
    rw [ouCellCoef, abs_mul, abs_of_nonneg hR.le]
    exact mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs) hR.le
  calc
    _ ≤ ∑ x ∈ F, V x * m x := by
      refine Finset.sum_le_sum fun x _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun y _ => ?_
      calc
        _ ≤ |ouCellCoef f R x * ouCellCoef f R y * latticeGreen (y - x)| := le_abs_self _
        _ ≤ _ := by
          rw [abs_mul, abs_mul]
          have hmul := mul_le_mul (hcoef x) (hcoef y) (abs_nonneg _) (mul_nonneg hR.le (hmn x))
          have h := mul_le_mul_of_nonneg_right hmul (abs_nonneg (latticeGreen (y - x)))
          convert h using 1
          ring
    _ ≤ ∑ x ∈ F, (B * D) * m x := by
      refine Finset.sum_le_sum fun x _ => ?_
      dsimp only [m]
      rw [← integral_const_mul, ← integral_const_mul]
      refine integral_mono_ae (hf.integrableOn.const_mul _) (hf.integrableOn.const_mul _) ?_
      filter_upwards [self_mem_ae_restrict (hSm x)] with u hu
      exact mul_le_mul_of_nonneg_right
        (ou_green_abs_cell_sum_le f F hB.le (hgreen R) hK x u hu) (abs_nonneg _)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ hBD
      have hd {x y : Site} (hne : x ≠ y) : Disjoint (S x) (S y) :=
        Set.disjoint_left.mpr fun _ hx hy => hne (hx.symm.trans hy)
      change (∑ x ∈ F, ∫ u in S x, |f u|) ≤ _
      rw [← integral_biUnion_finset F (fun x _ => hSm x) (fun _ _ _ _ hne => hd hne)
        (fun _ _ => hf.integrableOn)]
      exact setIntegral_le_integral hf (Eventually.of_forall fun u => abs_nonneg (f u))

end Phi44.Proofs
