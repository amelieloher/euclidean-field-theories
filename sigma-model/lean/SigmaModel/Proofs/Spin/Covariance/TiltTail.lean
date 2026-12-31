module

public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-! L3683–L3687. Hölder's inequality controls the removal of the Gaussian
radius tail from each fourth- or second-moment factor. -/

public section

namespace SigmaModel.SpinCovarianceProof

open MeasureTheory
open scoped ENNReal

/-- Restricting a function to the exceptional event gains the corresponding
power of its probability. -/
theorem indicator_lp_tail {X E : Type} [MeasurableSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (μ : Measure X) (s : Set X) (hs : MeasurableSet s)
    (p q : ℝ≥0∞) (hq : q ≠ 0) (hq' : q ≠ ∞) [ENNReal.HolderTriple q q p]
    (f : X → E) (hf : MemLp f q μ) :
    eLpNorm (s.indicator f) p μ ≤ μ s ^ (q.toReal)⁻¹ * eLpNorm f q μ := by
  let χ : X → ℝ := s.indicator (fun _ => 1)
  have hχ : StronglyMeasurable χ := stronglyMeasurable_const.indicator hs
  have he : s.indicator f = χ • f := by
    funext x
    by_cases hx : x ∈ s <;> simp [χ,hx]
  rw [he]
  refine (eLpNorm_smul_le_mul_eLpNorm (p := q) (q := q)
    hχ.aestronglyMeasurable hf.aestronglyMeasurable).trans_eq ?_
  rw [eLpNorm_indicator_const hs.nullMeasurableSet hq hq']
  simp [one_div]

end SigmaModel.SpinCovarianceProof
