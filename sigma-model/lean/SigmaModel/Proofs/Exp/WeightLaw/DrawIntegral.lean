module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Finite draw sums of parameter integral differences (L7087–L7092). -/

public section

namespace SigmaModel.WeightLaw

open MeasureTheory

/-- A pointwise bound on the difference of the two inner integrals is preserved by
the outer probability average, and the sum over draws pays their cardinality. -/
theorem draw_integral_difference {ι Ω W : Type*} [Fintype ι] [MeasurableSpace Ω]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f g : ι → Ω → W) {M : ℝ}
    (hf : ∀ i, Integrable (f i) μ) (hg : ∀ i, Integrable (g i) μ)
    (h : ∀ i z, ‖f i z-g i z‖ ≤ M) :
    ‖(∑ i, ∫ z, f i z ∂μ) - ∑ i, ∫ z, g i z ∂μ‖ ≤
      (Fintype.card ι : ℝ)*M := by
  classical
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : ι, M := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← integral_sub (hf i) (hg i)]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hi : Integrable (fun z => ‖f i z - g i z‖) μ := ((hf i).sub (hg i)).norm
      exact (integral_mono hi (integrable_const M) (h i)).trans_eq (by simp)
    _ = _ := by simp

end SigmaModel.WeightLaw
