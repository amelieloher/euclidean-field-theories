module

public import KPZ.Statements.Sec07.OrderedMatrix
import KPZ.Proofs.Foundations.Maps.Torus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import KPZ.Proofs.Sec06.Contraction.Heat
import KPZ.Proofs.Common.CellDilation

/-! The cell mean and Gaussian smoothing under the dilation of the proof of Proposition 7.6. -/

public section

open MeasureTheory
open scoped ENNReal

namespace KPZ.OrderedProof

theorem ordered_rescale_measurable (a : ℝ) : Measurable (rescaleHeight a) :=
  (ContinuousMap.continuous_precomp ⟨_, continuous_const_smul a⟩).measurable

theorem ordered_rescale_inverse {a : ℝ} (ha : a ≠ 0) (h : Height) :
    rescaleHeight a⁻¹ (rescaleHeight a h) = h := by
  ext x
  change h (a • (a⁻¹ • x)) = h x
  rw [smul_smul, mul_inv_cancel₀ ha, one_smul]

theorem ordered_center_scale {a : ℝ} (ha : 0 < a) {l : ℝ≥0∞} (h : Height) :
    center (l / ENNReal.ofReal a) (rescaleHeight a h) = rescaleHeight a (center l h) := by
  have hm : cellMean (l / ENNReal.ofReal a) (rescaleHeight a h) = cellMean l h := by
    have hg : Measurable (fun x : Plane => h (a • x)) :=
      (h.continuous.comp (continuous_const_smul a)).measurable
    have hi := integral_map (μ := volume.restrict (cell l))
      (measurable_const_smul a⁻¹ : Measurable (fun x : Plane => a⁻¹ • x)).aemeasurable
      hg.aestronglyMeasurable
    rw [KPZ.map_cell_dilation ha, integral_smul_measure, ENNReal.toReal_ofReal (sq_nonneg a)] at hi
    simp only [smul_smul, mul_inv_cancel₀ ha.ne', one_smul, smul_eq_mul] at hi
    unfold cellMean
    change _ * (∫ x in cell (l / ENNReal.ofReal a), h (a • x)) = _
    rw [← hi, ENNReal.toReal_div, ENNReal.toReal_ofReal ha.le, div_pow]
    by_cases hL : l.toReal = 0
    · simp [hL]
    · field_simp
  ext x
  change h (a • x) - cellMean (l / ENNReal.ofReal a) (rescaleHeight a h) =
    h (a • x) - cellMean l h
  rw [hm]

theorem ordered_smooth_scale {a : ℝ} (ha : 0 < a) (h : Height) :
    smoothedHeight 1 (rescaleHeight a h) 0 = smoothedHeight (a ^ 2) h 0 := by
  let e : Plane ≃ᵐ Plane := MeasurableEquiv.smul₀ a⁻¹ (inv_ne_zero ha.ne')
  have hea (x : Plane) : a • e x = x := by
    change a • a⁻¹ • x = x
    rw [smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
  have ha₂ : a ^ 2 ≠ 0 := pow_ne_zero _ ha.ne'
  let g (x : Plane) := heatKernel 1 (0-x) * Real.exp (h (a • x))
  have hg (x : Plane) : g (e x) = a^2 * (heatKernel (a^2) (0-x) * Real.exp (h x)) := by
    have hh := KPZ.Contraction.heat_rescale ha (sq_pos_of_pos ha) (0-e x)
    rw [smul_sub, smul_zero, hea, div_self ha₂] at hh
    dsimp only [g]
    rw [hea, hh, ← mul_assoc (a^2), ← mul_assoc (a^2) ((a^2)⁻¹), mul_inv_cancel₀ ha₂, one_mul]
  have hi := integral_map_equiv (μ := volume) e g
  change (∫ x, g x ∂(volume : Measure Plane).map (fun x : Plane => a⁻¹ • x)) = _ at hi
  rw [KPZ.map_volume_dilation ha, integral_smul_measure, ENNReal.toReal_ofReal (sq_nonneg a)] at hi
  simp only [hg, integral_const_mul, smul_eq_mul, mul_right_inj' ha₂] at hi
  exact congrArg Real.log hi

end KPZ.OrderedProof
