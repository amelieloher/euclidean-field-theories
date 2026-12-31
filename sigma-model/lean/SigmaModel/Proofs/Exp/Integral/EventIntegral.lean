module

public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! An integral supported by a simultaneous-failure event, L1583–L1590. -/

public section

namespace SigmaModel.ExpIntegral

open MeasureTheory
open scoped ENNReal

/-- Bound a Bochner integral by a uniform norm bound times the measure of its support. -/
theorem norm_integral_le_event {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (μ : Measure Ω) (S : Set Ω) (hS : MeasurableSet S)
    (f : Ω → E) (D B : ℝ) (hD : 0 ≤ D) (hB : 0 ≤ B)
    (hf : ∀ z, ‖f z‖ ≤ D) (hzero : ∀ z ∉ S, f z = 0)
    (hμ : μ S ≤ ENNReal.ofReal B) :
    ‖∫ z, f z ∂μ‖ ≤ D * B := by
  classical
  have hfinite : μ S ≠ ∞ := (hμ.trans_lt ENNReal.ofReal_lt_top).ne
  have hi : Integrable (S.indicator fun _ : Ω => D) μ :=
    (integrable_indicator_iff hS).2 (integrableOn_const hfinite)
  refine (norm_integral_le_of_norm_le hi (Filter.Eventually.of_forall fun z => ?_)).trans ?_
  · by_cases hz : z ∈ S
    · simpa [Set.indicator_of_mem hz] using hf z
    · simp [Set.indicator_of_notMem hz, hzero z hz]
  · rw [integral_indicator_const D hS, smul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left
      ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hμ).trans_eq (ENNReal.toReal_ofReal hB)) hD

end SigmaModel.ExpIntegral
