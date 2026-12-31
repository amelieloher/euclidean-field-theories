module

public import SigmaModel.Defs.Spins
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-! Normalization estimates for the interpolation at P2:L4596–4602. -/

public section

namespace SigmaModel.ProbPath

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Normalize a nonzero vector, with a supplied unit vector at zero. -/
def unitize (p : Metric.sphere (0 : E) 1) (v : E) : Metric.sphere (0 : E) 1 :=
  if h : ‖v‖ = 0 then p else
    ⟨‖v‖⁻¹ • v, by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ h]⟩

/-- The radial normalization with the specified fallback is a Borel map. -/
theorem measurable_unitize [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (p : Metric.sphere (0 : E) 1) : Measurable (unitize p) := by
  apply (MeasurableEmbedding.subtype_coe
    Metric.isClosed_sphere.measurableSet).measurable_comp_iff.mp
  have h : (Subtype.val ∘ unitize p) = fun v : E =>
      if ‖v‖ = 0 then (p : E) else ‖v‖⁻¹ • v := by
    funext v
    simp only [Function.comp_apply, unitize]
    split_ifs <;> rfl
  rw [h]
  exact Measurable.ite (measurableSet_eq_fun measurable_id.norm measurable_const)
    measurable_const (measurable_id.norm.inv.smul measurable_id)

theorem unitize_coe (p : Metric.sphere (0 : E) 1) {v : E} (h : 0 < ‖v‖) :
    (unitize p v : E) = ‖v‖⁻¹ • v := by
  simp [unitize, h.ne']

theorem unitize_unit (p v : Metric.sphere (0 : E) 1) :
    unitize p (v : E) = v := by
  apply Subtype.ext
  rw [unitize_coe p (by rw [norm_eq_of_mem_sphere]; norm_num), norm_eq_of_mem_sphere]
  simp

/-- On vectors whose norms are bounded below, radial normalization is Lipschitz. -/
theorem unitize_dist (p : Metric.sphere (0 : E) 1) {δ : ℝ} (hδ : 0 < δ)
    {v w : E} (hv : δ ≤ ‖v‖) (hw : δ ≤ ‖w‖) :
    dist (unitize p v) (unitize p w) ≤ (2 / δ) * dist v w := by
  have hv' := hδ.trans_le hv
  have hw' := hδ.trans_le hw
  rw [Subtype.dist_eq, unitize_coe p hv', unitize_coe p hw', dist_eq_norm, dist_eq_norm]
  have he : ‖v‖⁻¹ • v - ‖w‖⁻¹ • w =
      ‖v‖⁻¹ • (v - w) + (‖v‖⁻¹ - ‖w‖⁻¹) • w := by
    simp only [smul_sub, sub_smul]
    abel
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr hv'.le), inv_sub_inv hv'.ne' hw'.ne',
    abs_div, abs_of_pos (mul_pos hv' hw'), div_mul_eq_mul_div]
  have he' : |‖w‖ - ‖v‖| * ‖w‖ / (‖v‖ * ‖w‖) = ‖v‖⁻¹ * |‖w‖ - ‖v‖| := by
    field_simp
  rw [he']
  have hab := abs_norm_sub_norm_le w v
  rw [norm_sub_rev w v] at hab
  calc
    _ ≤ ‖v‖⁻¹ * ‖v - w‖ + ‖v‖⁻¹ * ‖v - w‖ :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hab (by positivity))
    _ = (2 * ‖v‖⁻¹) * ‖v - w‖ := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ hδ hv) (by norm_num)

end

end SigmaModel.ProbPath
