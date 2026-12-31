module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! Convert the second moment norm to the integral in L7840 and L7844. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.PointTailLine

/-- A bound on the L² norm gives a squared-norm integral bound. -/
theorem integral_norm_sq_le_of_eLpNorm_le {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {μ : Measure Ω} {f : Ω → E} {K : ℝ} (hK : 0 ≤ K)
    (hf : AEStronglyMeasurable f μ) (h : eLpNorm f 2 μ ≤ ENNReal.ofReal K) :
    (∫ q, ‖f q‖ ^ 2 ∂μ) ≤ K ^ 2 := by
  have hm : MemLp f 2 μ := h.trans_lt ENNReal.ofReal_lt_top
  have hi := hm.integrable_norm_rpow (by norm_num) (by simp)
  have hi' : Integrable (fun q => ‖f q‖ ^ 2) μ := by simpa using hi
  have he := eLpNorm_norm_rpow (p := 1) f hf (by norm_num : (0 : ℝ) < 2)
  norm_num at he
  have he' : eLpNorm (fun q => ‖f q‖ ^ 2) 1 μ = ENNReal.ofReal (∫ q, ‖f q‖ ^ 2 ∂μ) := by
    rw [eLpNorm_one_eq_lintegral_enorm hi'.aestronglyMeasurable,
      ofReal_integral_eq_lintegral_ofReal hi' (ae_of_all _ fun q => sq_nonneg _)]
    congr 1
    funext q
    rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]
  rw [he'] at he
  apply (ENNReal.ofReal_le_ofReal_iff (sq_nonneg K)).mp
  rw [he, ENNReal.ofReal_pow hK]
  exact pow_le_pow_left' h _

end SigmaModel.PointTailLine
