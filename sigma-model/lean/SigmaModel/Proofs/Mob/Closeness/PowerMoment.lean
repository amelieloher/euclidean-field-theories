module

public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-! A power majorant for high moments, used in L5303–L5307. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.MobClose

/-- A power majorant transfers a higher moment to a lower moment. -/
theorem power_majorant {Ω E F : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [NormedAddCommGroup F] {f : Ω → E} {g : Ω → F}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    {p r A C : ℝ} (hp : 0 ≤ p) (hr : 0 < r) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (h : ∀ q, ‖g q‖ ≤ A * ‖f q‖ ^ r)
    (hF : eLpNorm f (ENNReal.ofReal (p * r)) μ ≤ ENNReal.ofReal C) :
    eLpNorm g (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (A * C ^ r) := by
  calc
    _ ≤ eLpNorm (fun q => A * ‖f q‖ ^ r) (ENNReal.ofReal p) μ := by
      apply eLpNorm_mono hg
      intro q
      rw [Real.norm_of_nonneg (mul_nonneg hA (Real.rpow_nonneg (norm_nonneg _) _))]
      exact h q
    _ = ENNReal.ofReal A * (eLpNorm f (ENNReal.ofReal (p * r)) μ) ^ r := by
      rw [show (fun q => A * ‖f q‖ ^ r) = A • (fun q => ‖f q‖ ^ r) from rfl,
        eLpNorm_const_smul, Real.enorm_eq_ofReal hA,
        eLpNorm_norm_rpow f hf hr, ← ENNReal.ofReal_mul hp]
    _ ≤ _ := by
      rw [ENNReal.ofReal_mul hA, ← ENNReal.ofReal_rpow_of_nonneg hC hr.le]
      exact mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow hF hr.le) bot_le

end SigmaModel.MobClose
