module

public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! Normalizing the initial direction in FieldCouplingDirection, L8181–L8184. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.FieldCouplingDirection

/-- The normalized vector is close to a vector in the unit ball if their
difference and the latter's squared norm deficit are small. -/
theorem normalize_sub_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (z v : V) (hv : ‖v‖ ≤ 1) :
    ‖‖z‖⁻¹ • z - v‖ ≤ 2 * ‖z - v‖ + (1 - ‖v‖ ^ 2) := by
  have hd : ‖‖z‖⁻¹ • z - z‖ ≤ |1 - ‖z‖| := by
    by_cases hz : z = 0
    · simp [hz]
    · calc
        _ = ‖(‖z‖⁻¹ - 1) • z‖ := by rw [sub_smul, one_smul]
        _ = |(‖z‖⁻¹ - 1) * ‖z‖| := by
          rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg z)]
        _ = |1 - ‖z‖| := by
          rw [sub_mul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz), one_mul]
        _ ≤ _ := le_rfl
  have ha : |1 - ‖z‖| ≤ (1 - ‖v‖) + ‖z - v‖ := by
    calc
      _ = |(1 - ‖v‖) + (‖v‖ - ‖z‖)| := by congr 1; ring
      _ ≤ |1 - ‖v‖| + |‖v‖ - ‖z‖| := abs_add_le _ _
      _ ≤ _ := by
        rw [abs_of_nonneg (sub_nonneg.mpr hv), abs_sub_comm]
        exact add_le_add_right (abs_norm_sub_norm_le z v) _
  calc
    _ ≤ ‖‖z‖⁻¹ • z - z‖ + ‖z - v‖ := by
      simpa only [dist_eq_norm] using dist_triangle (‖z‖⁻¹ • z) z v
    _ ≤ _ := by nlinarith [norm_nonneg v, mul_nonneg (norm_nonneg v) (sub_nonneg.mpr hv)]

/-- The same estimate in an Lp norm, with the pointwise deficit nonnegative. -/
theorem normalize_eLpNorm_le {Ω V : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V]
    [BorelSpace V] [SecondCountableTopology V]
    {P : Measure Ω} {p : ℝ≥0∞} (hp : 1 ≤ p) {z v : Ω → V}
    (hz : Measurable z) (hv : Measurable v) (hunit : ∀ o, ‖v o‖ ≤ 1) :
    eLpNorm (fun o => ‖z o‖⁻¹ • z o - v o) p P ≤
      2 * eLpNorm (z - v) p P + eLpNorm (fun o => 1 - ‖v o‖ ^ 2) p P := by
  let f : Ω → ℝ := fun o => ‖z o - v o‖
  let g : Ω → ℝ := fun o => 1 - ‖v o‖ ^ 2
  have hm := (hz.norm.inv.smul hz).sub hv
  calc
    _ ≤ eLpNorm ((2 : ℝ) • f + g) p P :=
      eLpNorm_mono_real hm.aestronglyMeasurable fun o => normalize_sub_le _ _ (hunit o)
    _ ≤ eLpNorm ((2 : ℝ) • f) p P + eLpNorm g p P := eLpNorm_add_le hp
    _ = _ := by
      rw [eLpNorm_const_smul]
      have hf : eLpNorm f p P = eLpNorm (z - v) p P :=
        eLpNorm_norm _ (hz.sub hv).aestronglyMeasurable
      rw [hf]
      norm_num [Real.enorm_eq_ofReal_abs, g]

end SigmaModel.FieldCouplingDirection
