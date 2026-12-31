module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! Finite weighted moment estimates for FieldScoreTransport, L8051–L8055. -/

public section

namespace SigmaModel.Tools

open MeasureTheory
open scoped ENNReal

/-- Minkowski's inequality for finite sums of tests with bounded random coefficients. -/
theorem bounded_coefficient_sum_moment {Ω I E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure Ω} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (s : Finset I) (a : I → Ω → ℝ) (f : I → Ω → E)
    (A C : I → ℝ) (hA : ∀ i ∈ s, 0 ≤ A i) (hC : ∀ i ∈ s, 0 ≤ C i)
    (ha : ∀ i ∈ s, AEStronglyMeasurable (a i) μ)
    (hb : ∀ i ∈ s, ∀ᵐ q ∂μ, ‖a i q‖ ≤ A i)
    (hf : ∀ i ∈ s, MemLp (f i) p μ ∧ eLpNorm (f i) p μ ≤ ENNReal.ofReal (C i)) :
    MemLp (fun q => ∑ i ∈ s, a i q • f i q) p μ ∧
    eLpNorm (fun q => ∑ i ∈ s, a i q • f i q) p μ ≤
      ENNReal.ofReal (∑ i ∈ s, A i * C i) := by
  let v (i : I) (q : Ω) := a i q • f i q
  have hm (i : I) (hi : i ∈ s) : AEStronglyMeasurable (v i) μ :=
    (ha i hi).smul (hf i hi).1.aestronglyMeasurable
  have hdom (i : I) (hi : i ∈ s) : ∀ᵐ q ∂μ, ‖v i q‖ ≤ A i * ‖f i q‖ := by
    filter_upwards [hb i hi] with q hq
    rw [show v i q = a i q • f i q from rfl, norm_smul]
    exact mul_le_mul_of_nonneg_right hq (norm_nonneg _)
  have hv (i : I) (hi : i ∈ s) : MemLp (v i) p μ :=
    (hf i hi).1.of_le_mul (hm i hi) (hdom i hi)
  have hn (i : I) (hi : i ∈ s) : eLpNorm (v i) p μ ≤ ENNReal.ofReal (A i * C i) := by
    rw [ENNReal.ofReal_mul (hA i hi)]
    exact (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hm i hi) (hdom i hi) _).trans
      (mul_le_mul_right (hf i hi).2 _)
  change MemLp (fun q => ∑ i ∈ s, v i q) p μ ∧ _
  have he : (fun q => ∑ i ∈ s, v i q) = ∑ i ∈ s, v i := by
    funext q
    simp only [Finset.sum_apply]
  rw [he]
  refine ⟨?_, (eLpNorm_sum_le hp).trans ?_⟩
  · rw [← he]
    exact memLp_finsetSum _ hv
  rw [ENNReal.ofReal_sum_of_nonneg (fun i hi => mul_nonneg (hA i hi) (hC i hi))]
  exact Finset.sum_le_sum hn

end SigmaModel.Tools
