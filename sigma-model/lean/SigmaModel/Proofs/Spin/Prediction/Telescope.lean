module

public import SigmaModel.Statements.Spin.Prediction
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Conditional telescope
L3516–L3517 and L3544–L3548. The induction on the reverse kernels sums
the one-step conditional defects with the earlier amplitude weights.
-/

public section

namespace SigmaModel.SpinPredictionBounds

open MeasureTheory
open scoped ENNReal NNReal

theorem lp_sub_triangle {Ω E : Type} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {μ : Measure Ω} {p : ℝ≥0} (hp : 1 ≤ p) {f g : Ω → E} {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hf : SpinLpLe μ p f A) (hg : SpinLpLe μ p g B) :
    SpinLpLe μ p (f + g) (A+B) := by
  refine ⟨hf.1.add hg.1, ?_⟩
  rw [ENNReal.ofReal_add hA hB]
  exact (eLpNorm_add_le (by exact_mod_cast hp : (1 : ℝ≥0∞) ≤ p)).trans (add_le_add hf.2 hg.2)

theorem lp_scale {Ω E : Type} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure Ω} {p : ℝ≥0} {f : Ω → E} {A a : ℝ} (ha : 0 ≤ a)
    (hf : SpinLpLe μ p f A) : SpinLpLe μ p (a • f) (a*A) := by
  refine ⟨hf.1.const_smul _, ?_⟩
  rw [eLpNorm_const_smul, Real.enorm_of_nonneg ha, ENNReal.ofReal_mul ha]
  exact mul_le_mul_right hf.2 _

end SigmaModel.SpinPredictionBounds
