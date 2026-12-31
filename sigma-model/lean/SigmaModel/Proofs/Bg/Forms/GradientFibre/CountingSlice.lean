module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Slicing a counting-measure field

Reading any fixed site of an L² field is contractive (L209, L220,
L239–L241).
-/

public section

open MeasureTheory

namespace SigmaModel

variable {X J E : Type*} [MeasurableSpace X] [MeasurableSpace J]
  [Countable J] [MeasurableSingletonClass J] [NormedAddCommGroup E]
  {μ : Measure X} [SFinite μ]

/-- Each counting-measure slice has square integral bounded by the full square integral. -/
theorem countingSlice_sq_integral {u : X × J → E} (hu : MemLp u 2 (μ.prod Measure.count))
    (j : J) : Integrable (fun x => ‖u (x, j)‖ ^ 2) μ ∧
      (∫ x, ‖u (x, j)‖ ^ 2 ∂μ) ≤ ∫ z, ‖u z‖ ^ 2 ∂(μ.prod Measure.count) := by
  let U : X × J → ℝ := fun z => ‖u z‖ ^ 2
  have hi : Integrable U (μ.prod Measure.count) :=
    (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).1 hu
  have hh (x : J) : Integrable (fun q => U (q, x)) μ :=
    Measure.ae_count_iff.mp hi.prod_left_ae x
  refine ⟨hh j, ?_⟩
  change (∫ q, U (q, j) ∂μ) ≤ ∫ z, U z ∂(μ.prod Measure.count)
  rw [integral_prod_symm _ hi, integral_countable hi.integral_prod_right]
  simp only [measureReal_def, Measure.count_singleton, ENNReal.toReal_one, one_smul]
  have hnon (x : J) : 0 ≤ ∫ q, U (q, x) ∂μ :=
    integral_nonneg fun _ => sq_nonneg _
  have hs : Summable fun x => ∫ q, U (q, x) ∂μ := by
    convert integrable_count_iff.mp hi.integral_prod_right using 1
    exact funext fun x => (Real.norm_of_nonneg (hnon x)).symm
  simpa using hs.sum_le_tsum {j} (fun x _ => hnon x)

end SigmaModel
