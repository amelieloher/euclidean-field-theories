module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Squared norms of finite averages, used in PointTail at L7839–L7841. -/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.PointTail

/-- The second moment of a scaled finite sum is the sum of pairwise inner products. -/
theorem integral_norm_smul_sum_sq {Ω ι E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ : Measure Ω) (s : Finset ι) (f : ι → Ω → E) (a : ℝ)
    (h : ∀ i ∈ s, ∀ j ∈ s, Integrable (fun q => inner ℝ (f i q) (f j q)) μ) :
    (∫ q, ‖a • ∑ i ∈ s, f i q‖ ^ 2 ∂μ) =
      a ^ 2 * ∑ i ∈ s, ∑ j ∈ s, ∫ q, inner ℝ (f i q) (f j q) ∂μ := by
  have he (q : Ω) : ‖a • ∑ i ∈ s, f i q‖ ^ 2 =
      a ^ 2 * ∑ i ∈ s, ∑ j ∈ s, inner ℝ (f i q) (f j q) := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← real_inner_self_eq_norm_sq,
      sum_inner]
    simp only [inner_sum]
  simp only [he, integral_const_mul]
  congr 1
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl fun i hi => integral_finsetSum _ fun j hj => h i hi j hj
  · exact fun i hi => integrable_finsetSum _ fun j hj => h i hi j hj

end SigmaModel.PointTail
