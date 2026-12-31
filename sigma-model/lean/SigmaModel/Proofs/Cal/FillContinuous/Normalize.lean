module

public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

/-! Radial normalization away from zero for `CalFillContinuous` (P2:L4596–4602). -/

public section

namespace SigmaModel.CalFillContinuous

open NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Radial normalization with a prescribed value at the origin. -/
noncomputable def sphereRead (p : Metric.sphere (0 : E) 1) (u : E) :
    Metric.sphere (0 : E) 1 := by
  classical
  exact if hu : u = 0 then p else
    ⟨NormedSpace.normalize u, mem_sphere_zero_iff_norm.mpr (norm_normalize hu)⟩

@[simp] theorem sphereRead_zero (p : Metric.sphere (0 : E) 1) : sphereRead p 0 = p := by
  simp [sphereRead]

theorem sphereRead_val (p : Metric.sphere (0 : E) 1) {u : E} (hu : u ≠ 0) :
    (sphereRead p u : E) = ‖u‖⁻¹ • u := by
  simp [sphereRead, hu, NormedSpace.normalize]

theorem sphereRead_of_mem (p u : Metric.sphere (0 : E) 1) : sphereRead p u.val = u := by
  have hunit := mem_sphere_zero_iff_norm.mp u.property
  have hu : u.val ≠ 0 := by intro h; simp [h] at hunit
  apply Subtype.ext
  rw [sphereRead_val p hu, hunit, inv_one, one_smul]

theorem measurable_sphereRead [MeasurableSpace E] [BorelSpace E]
    (p : Metric.sphere (0 : E) 1) : Measurable (sphereRead p) := by
  classical
  apply Measurable.subtype_mk
  have h : (fun u : E => (sphereRead p u : E)) =
      ({0} : Set E).piecewise (fun _ => p.val) (fun u => ‖u‖⁻¹ • u) := by
    funext u
    by_cases hu : u = 0 <;> simp [sphereRead, hu, NormedSpace.normalize]
  change Measurable (fun u : E => (sphereRead p u : E))
  rw [h]
  exact measurable_const.piecewise (measurableSet_singleton _)
    (measurable_norm.inv.smul measurable_id)

/-- Radial normalization is Lipschitz where the norm is bounded below. -/
theorem sphereRead_dist (p : Metric.sphere (0 : E) 1) {u w : E} {r : ℝ} (hr : 0 < r)
    (hu : r ≤ ‖u‖) (hw : r ≤ ‖w‖) :
    dist (sphereRead p u) (sphereRead p w) ≤ (2 / r) * dist u w := by
  have hu' : 0 < ‖u‖ := hr.trans_le hu
  have hw' : 0 < ‖w‖ := hr.trans_le hw
  change dist (sphereRead p u : E) (sphereRead p w : E) ≤ _
  rw [dist_eq_norm, sphereRead_val p (norm_pos_iff.mp hu'),
    sphereRead_val p (norm_pos_iff.mp hw'), dist_eq_norm]
  have hsplit : ‖u‖⁻¹ • u - ‖w‖⁻¹ • w =
      ‖u‖⁻¹ • (u - w) + (‖u‖⁻¹ - ‖w‖⁻¹) • w := by
    rw [smul_sub, sub_smul]
    abel
  have habs : |‖u‖⁻¹ - ‖w‖⁻¹| * ‖w‖ = |‖w‖ - ‖u‖| / ‖u‖ := by
    rw [inv_sub_inv hu'.ne' hw'.ne', abs_div, abs_mul, abs_of_pos hu', abs_of_pos hw']
    field_simp
  have hrev : |‖w‖ - ‖u‖| ≤ ‖u - w‖ := by
    simpa only [dist_zero_right, Real.dist_eq, dist_eq_norm, sub_zero, Real.norm_eq_abs,
      norm_sub_rev w u] using
      dist_dist_dist_le_left w u 0
  calc
    _ ≤ ‖‖u‖⁻¹ • (u - w)‖ + ‖(‖u‖⁻¹ - ‖w‖⁻¹) • w‖ := hsplit ▸ norm_add_le _ _
    _ = (‖u - w‖ + |‖w‖ - ‖u‖|) / ‖u‖ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, habs,
        abs_of_pos (inv_pos.mpr hu'), add_div, div_eq_inv_mul (‖u - w‖)]
    _ ≤ (2 / r) * ‖u - w‖ := by
      calc
        _ ≤ (‖u - w‖ + ‖u - w‖) / ‖u‖ :=
          div_le_div_of_nonneg_right (add_le_add_right hrev _) hu'.le
        _ ≤ (‖u - w‖ + ‖u - w‖) / r :=
          div_le_div_of_nonneg_left (by positivity) hr hu
        _ = (2 / r) * ‖u - w‖ := by ring

end SigmaModel.CalFillContinuous
