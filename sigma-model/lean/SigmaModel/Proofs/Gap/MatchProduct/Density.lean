module

public import SigmaModel.Statements.Bg.Laws.TotalVariation
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Integral.Lebesgue.Sub

/-!
# Total variation of two densities and their common mass

General lemmas for `GapMatchProduct` (P2:L6074–6083): for two probability laws with densities
`f` and `g` relative to one measure, the total variation is at most `1 - a` exactly when the
common mass `∫ min f g` is at least `a`, for `a` in `[0, 1]`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.GapMatchProduct

variable {Y : Type*} [MeasurableSpace Y] {π : Measure Y} {f g : Y → ℝ≥0∞}

/-- On every measurable set one density exceeds the other by at most the missing mass. -/
private theorem withDensity_sub_le (hf : Measurable f) (hg : Measurable g)
    (hf1 : ∫⁻ y, f y ∂π = 1) {A : Set Y} (hA : MeasurableSet A) :
    π.withDensity f A - π.withDensity g A ≤ 1 - ∫⁻ y, min (f y) (g y) ∂π := by
  have hm : Measurable fun y => min (f y) (g y) := hf.min hg
  have hfin : ∫⁻ y, min (f y) (g y) ∂π ≠ ∞ :=
    ne_top_of_le_ne_top (hf1 ▸ ENNReal.one_ne_top) (lintegral_mono fun y => min_le_left _ _)
  have hsub : ∫⁻ y, (f y - min (f y) (g y)) ∂π = 1 - ∫⁻ y, min (f y) (g y) ∂π := by
    rw [lintegral_sub hm hfin (Filter.Eventually.of_forall fun y => min_le_left _ _), hf1]
  rw [withDensity_apply _ hA, withDensity_apply _ hA, tsub_le_iff_left, ← hsub]
  calc ∫⁻ y in A, f y ∂π
      = ∫⁻ y in A, (min (f y) (g y) + (f y - min (f y) (g y))) ∂π :=
        lintegral_congr fun y => (add_tsub_cancel_of_le (min_le_left _ _)).symm
    _ = ∫⁻ y in A, min (f y) (g y) ∂π + ∫⁻ y in A, (f y - min (f y) (g y)) ∂π :=
        lintegral_add_left hm _
    _ ≤ ∫⁻ y in A, g y ∂π + ∫⁻ y, (f y - min (f y) (g y)) ∂π :=
        add_le_add (lintegral_mono fun y => min_le_right _ _) (setLIntegral_le_lintegral _ _)

/-- A common mass at least `a` bounds the total variation by `1 - a`. -/
theorem tv_withDensity_le (hf : Measurable f) (hg : Measurable g)
    (hf1 : ∫⁻ y, f y ∂π = 1) (hg1 : ∫⁻ y, g y ∂π = 1) {a : ℝ} (ha : 0 ≤ a)
    (h : ENNReal.ofReal a ≤ ∫⁻ y, min (f y) (g y) ∂π) :
    Bg.tv (π.withDensity f) (π.withDensity g) ≤ ENNReal.ofReal (1 - a) := by
  have hb : 1 - ∫⁻ y, min (f y) (g y) ∂π ≤ ENNReal.ofReal (1 - a) := by
    rw [ENNReal.ofReal_sub 1 ha, ENNReal.ofReal_one]
    exact tsub_le_tsub_left h 1
  refine iSup₂_le fun A hA => le_trans ?_ hb
  have h1 := withDensity_sub_le (π := π) hf hg hf1 hA
  have h2 := withDensity_sub_le (π := π) hg hf hg1 hA
  simp only [min_comm (g _)] at h2
  rcases le_total (π.withDensity f A) (π.withDensity g A) with hle | hle
  · rwa [tsub_eq_zero_of_le hle, zero_add]
  · rwa [tsub_eq_zero_of_le hle, add_zero]

/-- A total variation at most `1 - a` forces a common mass at least `a`. -/
theorem le_lintegral_min_of_tv_le (hf : Measurable f) (hg : Measurable g)
    (hf1 : ∫⁻ y, f y ∂π = 1) (hg1 : ∫⁻ y, g y ∂π = 1) {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (h : Bg.tv (π.withDensity f) (π.withDensity g) ≤ ENNReal.ofReal (1 - a)) :
    ENNReal.ofReal a ≤ ∫⁻ y, min (f y) (g y) ∂π := by
  have hm : Measurable fun y => min (f y) (g y) := hf.min hg
  have hle1 : ∫⁻ y, min (f y) (g y) ∂π ≤ 1 := hf1 ▸ lintegral_mono fun y => min_le_left _ _
  have hfin : ∫⁻ y, min (f y) (g y) ∂π ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hle1
  let A : Set Y := {y | g y < f y}
  have hA : MeasurableSet A := measurableSet_lt hg hf
  have hgfin : ∫⁻ y in A, g y ∂π ≠ ∞ :=
    ne_top_of_le_ne_top (hg1 ▸ ENNReal.one_ne_top) (setLIntegral_le_lintegral _ _)
  have key : 1 - ∫⁻ y, min (f y) (g y) ∂π = π.withDensity f A - π.withDensity g A := by
    have hind : (fun y => f y - min (f y) (g y)) = A.indicator fun y => f y - g y := by
      funext y
      by_cases hy : y ∈ A
      · rw [Set.indicator_of_mem hy, min_eq_right (le_of_lt hy)]
      · rw [Set.indicator_of_notMem hy, min_eq_left (not_lt.mp hy), tsub_self]
    rw [withDensity_apply _ hA, withDensity_apply _ hA,
      ← lintegral_sub hg hgfin ((ae_restrict_mem hA).mono fun y hy => le_of_lt hy),
      ← lintegral_indicator hA, ← hind,
      lintegral_sub hm hfin (Filter.Eventually.of_forall fun y => min_le_left _ _), hf1]
  have hsup : π.withDensity f A - π.withDensity g A ≤
      Bg.tv (π.withDensity f) (π.withDensity g) :=
    le_trans le_self_add (le_iSup₂ (f := fun (B : Set Y) (_ : MeasurableSet B) =>
      (π.withDensity f B - π.withDensity g B) + (π.withDensity g B - π.withDensity f B)) A hA)
  have h' : 1 - ∫⁻ y, min (f y) (g y) ∂π ≤ 1 - ENNReal.ofReal a := by
    rw [key, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 ha]
    exact hsup.trans h
  exact (ENNReal.sub_le_sub_iff_left (ENNReal.ofReal_le_one.mpr ha1) ENNReal.one_ne_top).mp h'

end SigmaModel.GapMatchProduct
