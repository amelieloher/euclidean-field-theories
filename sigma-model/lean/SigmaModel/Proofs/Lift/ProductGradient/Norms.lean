module

public import SigmaModel.Statements.Bg.Lp.MixedNorm
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Moment monotonicity for the square counting norm used at L4241–L4243. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.Bg.MixedNorm

/-- On a probability space, finite higher moments bound the square counting norm
at every smaller exponent. -/
theorem squareNorm_mono_moment {Ω I E : Type*} [MeasurableSpace Ω] [Fintype I]
    [NormedAddCommGroup E] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p q : ℝ} (hpq : p ≤ q) {f : I → Ω → E}
    (hf : ∀ i, MemLp (f i) (ENNReal.ofReal q) μ) :
    squareNorm μ p f ≤ squareNorm μ q f := by
  unfold squareNorm
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro i _
  apply (sq_le_sq₀ lpNorm_nonneg lpNorm_nonneg).2
  rw [← ENNReal.ofReal_le_ofReal_iff lpNorm_nonneg,
    ofReal_lpNorm ((hf i).mono_exponent (ENNReal.ofReal_le_ofReal hpq)),
    ofReal_lpNorm (hf i)]
  exact eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hpq)

end SigmaModel.Bg.MixedNorm
