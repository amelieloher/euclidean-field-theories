module

public import SigmaModel.Proofs.Screen.Interior.InverseMeasurable
public import SigmaModel.Proofs.Screen.CommOne.Pointwise

/-!
# Weighted inverse norm sums
The inverse norm summation in L6044–L6049, for arbitrary continuous sources.
-/

public section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace SigmaModel.ScreenCommOne

open FormCalc

noncomputable section

/-- The averaged conditional inverse squared norm satisfies weighted Cauchy–Schwarz. -/
theorem inverse_sum_le {n t w p : ℕ} (hn : 2 ≤ n) (β h : ℝ)
    (hβ : 0 < β) (hh : 0 < h) (X : Finset (Site t w))
    (μ : Measure (Config (Site t w) n)) [IsFiniteMeasure μ]
    {ι : Type*} (S : Finset ι)
    (V : ι → Config (Site t w) n → Idx (Site t w) n (p + 1) → ℂ)
    (hV : ∀ i I, Continuous fun q => V i q I) (c : ι → ℂ)
    (wgt : ι → ℝ) (hw : ∀ i ∈ S, 0 < wgt i) :
    (∫ η, screenBoxInverse β h X (fun q I => ∑ i ∈ S, c i * V i q I) η ∂μ) ≤
      (∑ i ∈ S, wgt i) *
        ∑ i ∈ S, (‖c i‖ ^ 2 / wgt i) * ∫ η, screenBoxInverse β h X (V i) η ∂μ := by
  classical
  have hInt (i : ι) : Integrable (screenBoxInverse β h X (V i)) μ := by
    obtain ⟨hm, ⟨C, hC⟩, _⟩ := ScreenInverseMeasurable.proof n t w p hn β h hβ hh X
      (V i) (hV i)
    apply Integrable.of_bound (C := C) hm.aestronglyMeasurable
    filter_upwards [] with η
    rw [Real.norm_of_nonneg (show 0 ≤ screenBoxInverse β h X (V i) η from sq_nonneg _)]
    exact hC η
  have hpoint (η : Config (Site t w) n) :=
    inverse_sum_pointwise (by omega : 0 < n) β h X η S V hV c wgt hw
  calc
    _ ≤ ∫ η, (∑ i ∈ S, wgt i) * ∑ i ∈ S, (‖c i‖ ^ 2 / wgt i) *
        screenBoxInverse β h X (V i) η ∂μ :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _)
        ((integrable_finsetSum S fun i _ => (hInt i).const_mul _).const_mul _)
        (Filter.Eventually.of_forall hpoint)
    _ = _ := by
      rw [integral_const_mul, integral_finsetSum S fun i _ => (hInt i).const_mul _]
      simp only [integral_const_mul]

end

end SigmaModel.ScreenCommOne

