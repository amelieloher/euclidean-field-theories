module

public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Real integral Cauchy–Schwarz, P2:L6122–6130
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.ProbSchur

/-- Cauchy–Schwarz for real square-integrable functions. -/
theorem abs_integral_mul_le_sqrt {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ x, f x * g x ∂μ| ≤
      Real.sqrt (∫ x, f x ^ 2 ∂μ) * Real.sqrt (∫ x, g x ^ 2 ∂μ) := by
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (f := fun x => |f x|) (g := fun x => |g x|)
    (.of_forall fun _ => abs_nonneg _) (.of_forall fun _ => abs_nonneg _)
    (by simpa [Real.norm_eq_abs] using hf.norm)
    (by simpa [Real.norm_eq_abs] using hg.norm)
  simp only [Real.rpow_two, sq_abs, ← Real.sqrt_eq_rpow] at h
  exact (abs_integral_le_integral_abs (f := fun x => f x * g x)).trans
    (by simpa only [abs_mul] using h)

end SigmaModel.ProbSchur
