module

public import Phi44.Proofs.P1.OU.CellSums
public import Phi44.Proofs.P1.OU.TestGreenKernel
import Phi44.Proofs.P1.OU.GreenScaling
import Mathlib.MeasureTheory.Function.Floor

/-!
# Cell weights of bounded integrable tests

The physical-space Green estimate applies to general integrable cell
weights. In particular it applies to the difference between a smooth
test and its sampled step function.
-/

open Filter MeasureTheory Set

namespace Phi44.Proofs

/-- Cell coefficient for an integrable function, as in line 4934. -/
@[expose] public noncomputable def ouCellFunctionCoef (f : Space → ℝ) (R : ℝ) (x : Site) : ℝ :=
  R * ∫ y in floorSite R ⁻¹' {x}, f y

private theorem ou_test_green_abs_cell_sum_le {R B D : ℝ} (f : Space → ℝ) (hf : Integrable f) (F : Finset Site)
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
  have hfy : Integrable (fun v : Space => |f v|) := hf.abs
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

/-- The uniform Green bound for bounded integrable weights, with an
adjustable radius for the near contribution. -/
public theorem ou_cell_function_green_bound :
    ∃ B > (0 : ℝ), ∀ (f : Space → ℝ) (hf : Integrable f)
      (A : ℝ), 0 ≤ A → (∀ᵐ v ∂volume, |f v| ≤ A) →
      ∀ d > (0 : ℝ), ∀ R > (0 : ℝ), ∀ F : Finset Site,
        ∑ x ∈ F, ∑ y ∈ F, ouCellFunctionCoef f R x * ouCellFunctionCoef f R y * latticeGreen (y - x) ≤
          (B * (A * (d ^ 2 * ouTestGreenUnit) + (d ^ 2)⁻¹ * ∫ v, |f v|)) * ∫ u, |f u| := by
  obtain ⟨B, hB, hgreen⟩ := ou_rescaled_green_le
  refine ⟨B, hB, fun f hf A hA hSup d hd R hR F => ?_⟩
  let D := A * (d ^ 2 * ouTestGreenUnit) + (d ^ 2)⁻¹ * ∫ v, |f v|
  have hD : 0 ≤ D := add_nonneg (mul_nonneg hA (mul_nonneg (sq_nonneg _) ou_testGreenUnit_nonneg))
    (mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (integral_nonneg fun _ => abs_nonneg _))
  have hK (u : Space) := ou_test_green_kernel_le hf hd hSup u
  have hfAbs : Integrable (fun u : Space => |f u|) := hf.abs
  have hBD := mul_nonneg hB.le hD
  let S := fun x : Site => floorSite R ⁻¹' {x}
  let m := fun x => ∫ u in S x, |f u|
  let V := fun x => ∑ y ∈ F, R ^ 2 * |latticeGreen (y - x)| * m y
  have hm : Measurable (floorSite R) := Measurable.of_eval fun i =>
    Int.measurable_floor.comp (continuous_const.mul (PiLp.continuous_apply 2 _ i)).measurable
  have hSm (x : Site) : MeasurableSet (S x) := hm (measurableSet_singleton x)
  have hmn (x : Site) : 0 ≤ m x := integral_nonneg fun u => abs_nonneg (f u)
  have hcoef (x : Site) : |ouCellFunctionCoef f R x| ≤ R * m x := by
    rw [ouCellFunctionCoef, abs_mul, abs_of_nonneg hR.le]
    exact mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs) hR.le
  calc
    _ ≤ ∑ x ∈ F, V x * m x := by
      refine Finset.sum_le_sum fun x _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun y _ => ?_
      calc
        _ ≤ |ouCellFunctionCoef f R x * ouCellFunctionCoef f R y * latticeGreen (y - x)| := le_abs_self _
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
      refine integral_mono_ae (hfAbs.integrableOn.const_mul _) (hfAbs.integrableOn.const_mul _) ?_
      filter_upwards [self_mem_ae_restrict (hSm x)] with u hu
      exact mul_le_mul_of_nonneg_right
        (ou_test_green_abs_cell_sum_le f hf F hB.le (hgreen R) hK x u hu) (abs_nonneg _)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ hBD
      have hd {x y : Site} (hne : x ≠ y) : Disjoint (S x) (S y) :=
        Set.disjoint_left.mpr fun _ hx hy => hne (hx.symm.trans hy)
      change (∑ x ∈ F, ∫ u in S x, |f u|) ≤ _
      rw [← integral_biUnion_finset F (fun x _ => hSm x) (fun _ _ _ _ hne => hd hne)
        (fun _ _ => hfAbs.integrableOn)]
      exact setIntegral_le_integral hfAbs (Eventually.of_forall fun u => abs_nonneg (f u))

end Phi44.Proofs
