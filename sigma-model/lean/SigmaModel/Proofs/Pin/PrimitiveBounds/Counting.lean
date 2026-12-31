module

public import SigmaModel.Statements.Bg.Lp.MixedNorm

/-! Finite support counting for the mixed norm in L4699–L4707,
used by `PinPrimitiveBounds`. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.Bg.MixedNorm

/-- A uniform budget on the contributing labels gives a square-root support count. -/
theorem squareNorm_le_support {Ω ι V : Type*} [MeasurableSpace Ω] [Fintype ι]
    [NormedAddCommGroup V] (μ : Measure Ω) (p : ℝ) (f : ι → Ω → V)
    (S : Finset ι) (m : ℝ) (hm : 0 ≤ m)
    (hzero : ∀ i ∉ S, lpNorm (f i) (ENNReal.ofReal p) μ = 0)
    (hbound : ∀ i ∈ S, lpNorm (f i) (ENNReal.ofReal p) μ ≤ m) :
    squareNorm μ p f ≤ Real.sqrt S.card * m := by
  classical
  unfold squareNorm
  rw [← Real.sqrt_sq hm, ← Real.sqrt_mul (Nat.cast_nonneg _)]
  apply Real.sqrt_le_sqrt
  calc
    (∑ i, lpNorm (f i) (ENNReal.ofReal p) μ ^ 2) =
        ∑ i ∈ S, lpNorm (f i) (ENNReal.ofReal p) μ ^ 2 := by
          symm
          apply Finset.sum_subset (Finset.subset_univ S)
          intro i _ hi
          simp [hzero i hi]
    _ ≤ ∑ _i ∈ S, m ^ 2 := by
      exact Finset.sum_le_sum fun i hi =>
        pow_le_pow_left₀ lpNorm_nonneg (hbound i hi) 2
    _ = _ := by simp

end SigmaModel.Bg.MixedNorm
