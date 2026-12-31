module

public import KPZ.Defs.Heights
public import KPZ.Proofs.Common.Cell
public import KPZ.Proofs.Foundations.Maps.Torus
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Dilation of cells and their measures

A spatial dilation rescales area quadratically. When the side of the cell
is also rescaled, its average transforms by a change of variables.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace KPZ

private theorem preimage_cell_unit {a : ℝ} (ha : 0 < a) (l : ℝ≥0∞) :
    (fun z : Plane => a⁻¹ • z) ⁻¹' cell (l / ENNReal.ofReal a) = cell l := by
  ext x
  simp only [Set.mem_preimage, cell, Set.mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul]
  refine forall_congr' fun i => ?_
  have h0 : ENNReal.ofReal a ≠ 0 := (ENNReal.ofReal_pos.2 ha).ne'
  rw [ENNReal.lt_div_iff_mul_lt (Or.inl h0) (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul
    (by positivity)]
  have : 2 * |a⁻¹ * x i| * a = 2 * |x i| := by
    rw [abs_mul, abs_of_pos (inv_pos.2 ha)]
    field_simp
  rw [this]

/-- Inverse dilation multiplies planar volume by the square of the scale. -/
theorem map_volume_dilation {a : ℝ} (ha : 0 < a) :
    (volume : Measure Plane).map (fun x : Plane => a⁻¹ • x) = ENNReal.ofReal (a ^ 2) • volume := by
  rw [Measure.map_addHaar_smul volume (inv_ne_zero ha.ne'), finrank_euclideanSpace_fin]
  congr 2
  rw [inv_pow, inv_inv, abs_of_pos (pow_pos ha 2)]

/-- Inverse dilation maps a cell measure to the rescaled cell measure. -/
theorem map_cell_dilation {a : ℝ} (ha : 0 < a) (l : ℝ≥0∞) :
    (volume.restrict (cell l)).map (fun z : Plane => a⁻¹ • z) =
      ENNReal.ofReal (a ^ 2) • volume.restrict (cell (l / ENNReal.ofReal a)) := by
  have hv : Measurable fun z : Plane => a⁻¹ • z := measurable_const_smul _
  have h1 : (volume : Measure Plane).map (fun z : Plane => a⁻¹ • z) =
      ENNReal.ofReal (a ^ 2) • volume := by
    rw [Measure.map_addHaar_smul volume (inv_ne_zero ha.ne'), finrank_euclideanSpace_fin]
    congr 2
    rw [inv_pow, inv_inv, abs_of_pos (by positivity)]
  rw [← preimage_cell_unit ha l, ← Measure.restrict_map hv (Maps.measurableSet_cell _), h1,
    Measure.restrict_smul]

/-- Pullback by a dilation preserves the average on the rescaled cell. -/
theorem cellMean_dilate {l : ℝ≥0∞} (hlt : l < ⊤) {a : ℝ} (ha : 0 < a)
    (f : Plane → ℝ) :
    cellMean (l / ENNReal.ofReal a) (fun x => f (a • x)) = cellMean l f := by
  have hi : (∫ x in cell (l / ENNReal.ofReal a), f (a • x)) =
      (a ^ 2)⁻¹ * ∫ x in cell l, f x := by
    rw [← integral_indicator (Maps.measurableSet_cell _), ← integral_indicator
      (Maps.measurableSet_cell _)]
    let g := (cell l).indicator f
    have he (x : Plane) : (cell (l / ENNReal.ofReal a)).indicator (fun z => f (a • z)) x = g (a •
      x) := by
      change _ = (cell l).indicator f (a • x)
      by_cases hx : x ∈ cell (l / ENNReal.ofReal a)
      · rw [indicator_of_mem hx, indicator_of_mem ((smul_mem_cell_iff hlt ha x).2 hx)]
      · rw [indicator_of_notMem hx, indicator_of_notMem (fun h => hx ((smul_mem_cell_iff hlt ha
        x).1 h))]
    rw [funext he]
    rw [Measure.integral_comp_smul_of_nonneg volume g a (hR := ha.le),
      finrank_euclideanSpace_fin, smul_eq_mul]
  rw [cellMean, hi, cellMean, ENNReal.toReal_div, ENNReal.toReal_ofReal ha.le,
    div_pow, inv_div]
  field_simp [ha.ne']

end KPZ
