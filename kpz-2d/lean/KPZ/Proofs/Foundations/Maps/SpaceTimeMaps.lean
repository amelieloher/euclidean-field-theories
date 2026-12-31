module

public import KPZ.Statements.Transform
import KPZ.Proofs.Foundations.Maps.Torus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Prod
import KPZ.Proofs.Common.Noise
import KPZ.Proofs.Common.CellDilation

/-!
# The time shift with translation, the time reversal and the change of units

`SpaceTimeMaps` (Section 8.1, Section 8.3): the three maps of space-time used
by the paper preserve the measure of `ℝ × 𝕋_l`, up to the factor `a⁴` for the change of units.

The measure of `ℝ × 𝕋_l` is the product `dr ⊗ (dx on cell l)`. The shift is a skew product over
the translation `r ↦ r + s₀` whose fibre maps `z ↦ torusRep l (z + g r)` preserve `dx` on the cell
(`KPZ.Maps.map_torusRep_add`); the reversal is a product map; the change of units is a product of
two dilations, and `cell l` is carried to `cell (l / a)`.
-/

open MeasureTheory
open scoped ENNReal

namespace KPZ.Maps

private theorem shift_stmt (l : ℝ≥0∞) (hl : 0 < l) (s₀ : ℝ) (g : ℝ → Plane) (hg : Measurable g) :
    Measurable (spaceTimeShift l s₀ g) ∧
      (spaceTimeMeasure l).map (spaceTimeShift l s₀ g) = spaceTimeMeasure l := by
  have hm : Measurable (Function.uncurry fun (r : ℝ) (z : Plane) => torusRep l (z + g r)) :=
    (measurable_torusRep l).comp (measurable_snd.add (hg.comp measurable_fst))
  have hp := MeasurePreserving.skew_product (μa := (volume : Measure ℝ))
    (μc := volume.restrict (cell l)) (μd := volume.restrict (cell l))
    (measurePreserving_add_right volume s₀) hm
    (Filter.Eventually.of_forall fun r => map_torusRep_add l hl (g r))
  rw [KPZ.spaceTimeMeasure_eq]
  exact ⟨hp.measurable, hp.map_eq⟩

private theorem reversal_stmt (l : ℝ≥0∞) :
    Measurable spaceTimeReversal ∧
      (spaceTimeMeasure l).map spaceTimeReversal = spaceTimeMeasure l := by
  have hp := MeasurePreserving.skew_product (μa := (volume : Measure ℝ))
    (μc := volume.restrict (cell l)) (μd := volume.restrict (cell l))
    (g := fun _ z => z) (Measure.measurePreserving_neg volume) measurable_snd
    (Filter.Eventually.of_forall fun _ => Measure.map_id)
  rw [KPZ.spaceTimeMeasure_eq]
  exact ⟨hp.measurable, hp.map_eq⟩

private theorem unit_stmt (l : ℝ≥0∞) {a : ℝ} (ha : 0 < a) :
    Measurable (spaceTimeUnitChange a) ∧
      (spaceTimeMeasure l).map (spaceTimeUnitChange a) =
        ENNReal.ofReal ((a⁻¹ ^ 2) ^ 2)⁻¹ • spaceTimeMeasure (l / ENNReal.ofReal a) := by
  have hu : Measurable fun r : ℝ => r / a ^ 2 := measurable_id.div_const _
  have hv : Measurable fun z : Plane => a⁻¹ • z := measurable_const_smul _
  refine ⟨(hu.comp measurable_fst).prodMk (hv.comp measurable_snd), ?_⟩
  have h1 : (volume : Measure ℝ).map (fun r : ℝ => r / a ^ 2) =
      ENNReal.ofReal (a ^ 2) • volume := by
    have := Real.map_volume_mul_left (a := (a ^ 2)⁻¹) (by positivity)
    simp only [div_eq_inv_mul]
    rw [this, inv_inv, abs_of_pos (by positivity)]
  have h2 : spaceTimeUnitChange a = Prod.map (fun r : ℝ => r / a ^ 2) (fun z : Plane => a⁻¹ • z) :=
    rfl
  rw [KPZ.spaceTimeMeasure_eq, KPZ.spaceTimeMeasure_eq, h2, ← Measure.map_prod_map _ _ hu hv, h1,
    KPZ.map_cell_dilation ha, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  field_simp

end KPZ.Maps

namespace KPZ

/-- **The three maps satisfy the hypothesis of `MapNoise`** (`SpaceTimeMaps`). -/
public theorem spaceTimeMaps : SpaceTimeMaps.Stmt := by
  intro l hl
  exact ⟨fun s₀ g hg => Maps.shift_stmt l hl s₀ g hg, Maps.reversal_stmt l,
    fun a ha => Maps.unit_stmt l ha⟩

end KPZ
