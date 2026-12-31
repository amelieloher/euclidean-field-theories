module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Counting inequalities for grouped absolute masses, L7650–L7653. -/

public section

namespace SigmaModel.PointCounting

/-- Grouping absolute masses over fibres of cardinality at most `M` gives both
the total-mass and Cauchy–Schwarz bounds for their square norm. -/
theorem grouped_sqrt_sum {α γ : Type*} [Fintype γ] [DecidableEq γ]
    (s : Finset α) (g : α → γ) (a : α → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hc : ∀ y, ((s.filter fun x => g x = y).card : ℝ) ≤ M ^ 2) :
    (∑ y, (∑ x ∈ s.filter (fun x => g x = y), |a x|) ^ 2).sqrt ≤
      min (∑ x ∈ s, |a x|) (M * (∑ x ∈ s, a x ^ 2).sqrt) := by
  let S := fun y => s.filter (fun x => g x = y)
  let Γ := fun y => ∑ x ∈ S y, |a x|
  have hΓ (y : γ) : 0 ≤ Γ y := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have htotal : ∑ y, Γ y = ∑ x ∈ s, |a x| := Finset.sum_fiberwise s g _
  apply le_min
  · rw [← htotal]
    apply Real.sqrt_le_iff.mpr
    refine ⟨Finset.sum_nonneg fun y _ => hΓ y, ?_⟩
    rw [pow_two, Finset.sum_mul]
    exact Finset.sum_le_sum fun y _ => by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun z _ => hΓ z) (Finset.mem_univ y)) (hΓ y)
  · apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    calc
      _ ≤ ∑ y, M ^ 2 * ∑ x ∈ S y, a x ^ 2 := by
        apply Finset.sum_le_sum
        intro y _
        have h := Finset.sum_mul_sq_le_sq_mul_sq (S y) (fun _ => (1 : ℝ))
          (fun x => |a x|)
        simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one,
          sq_abs] at h
        exact h.trans (mul_le_mul_of_nonneg_right (hc y)
          (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      _ = _ := by rw [← Finset.mul_sum, Finset.sum_fiberwise s g]

end SigmaModel.PointCounting
