module

public import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! Weighted finite moment estimates for `FieldRefinedWeights`, L8120–L8125. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.RefinedWeights

/-- A common moment budget bounds a weighted finite sum by the absolute weight mass. -/
theorem weighted_finset_moment {Ω I F : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure Ω} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (S : Finset I) (w : I → ℝ) (u : I → Ω → F) (B : ℝ≥0∞)
    (hu : ∀ i ∈ S, eLpNorm (u i) p μ ≤ B) :
    eLpNorm (fun q => ∑ i ∈ S, w i • u i q) p μ ≤
      ENNReal.ofReal (∑ i ∈ S, |w i|) * B := by
  rw [show (fun q => ∑ i ∈ S, w i • u i q) = ∑ i ∈ S, w i • u i by
    funext q
    simp only [Finset.sum_apply, Pi.smul_apply]]
  refine (eLpNorm_sum_le hp).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => abs_nonneg (w i)), Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_eq_abs]
  exact mul_le_mul_right (hu i hi) _

/-- Subtract a common weight in each row, and use a separate moment budget for the
row averages. The scalar `c` is the normalization of those averages. -/
theorem refined_array_moment {Ω I J F : Type*} [MeasurableSpace Ω] [Fintype J]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure Ω} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (S : Finset I) (w : I → J → ℝ) (v : I → ℝ) (c : ℝ)
    (u : I → J → Ω → F) (D E : ℝ≥0∞)
    (hu : ∀ z ∈ S, ∀ i, eLpNorm (u z i) p μ ≤ D)
    (hv : ∀ z ∈ S, eLpNorm (fun q => c • ∑ i, u z i q) p μ ≤ E) :
    eLpNorm (fun q => ∑ z ∈ S, ∑ i, w z i • u z i q) p μ ≤
      ENNReal.ofReal (∑ z ∈ S, |v z|) * E +
        ENNReal.ofReal (∑ z ∈ S, ∑ i, |w z i - v z * c|) * D := by
  let d := fun z i => w z i - v z * c
  have hrow (z : I) (hz : z ∈ S) :
      eLpNorm (fun q => ∑ i, w z i • u z i q) p μ ≤
        ENNReal.ofReal |v z| * E + ENNReal.ofReal (∑ i, |d z i|) * D := by
    have he : (fun q => ∑ i, w z i • u z i q) =
        v z • (fun q => c • ∑ i, u z i q) + (fun q => ∑ i, d z i • u z i q) := by
      funext q
      simp only [Pi.add_apply, Pi.smul_apply, smul_smul, Finset.smul_sum, d,
        sub_smul, Finset.sum_sub_distrib]
      abel
    rw [he]
    refine (eLpNorm_add_le hp).trans (add_le_add ?_ ?_)
    · rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_eq_abs]
      exact mul_le_mul_right (hv z hz) _
    · exact weighted_finset_moment hp Finset.univ (d z) (u z) D (fun i _ => hu z hz i)
  rw [show (fun q => ∑ z ∈ S, ∑ i, w z i • u z i q) =
      ∑ z ∈ S, (fun q => ∑ i, w z i • u z i q) by
    funext q
    simp only [Finset.sum_apply]]
  refine (eLpNorm_sum_le hp).trans ((Finset.sum_le_sum hrow).trans_eq ?_)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
    ← ENNReal.ofReal_sum_of_nonneg (fun z _ => abs_nonneg (v z)),
    ← ENNReal.ofReal_sum_of_nonneg (fun z _ => Finset.sum_nonneg fun i _ => abs_nonneg (d z i))]

end SigmaModel.RefinedWeights
