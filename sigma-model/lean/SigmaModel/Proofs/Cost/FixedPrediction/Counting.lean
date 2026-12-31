module

public import SigmaModel.Proofs.Bg.Lp.Tools.MixedNorm

/-! Weighted counting estimates for the two crossing endpoints (L4972–L4976).
These estimates are independent of the law and the geometric realization of the cells. -/

public section

open scoped BigOperators
open Classical

namespace SigmaModel.CostFixedPrediction

/-- A weighted sum restricted to a predicate is bounded by the maximum
cardinality of the restricted fibres times the sum of the label weights. -/
theorem restricted_fibre_sum {I K : Type*} [Fintype I] [Fintype K] [DecidableEq K]
    (E : I → K) (P : I → Prop) [DecidablePred P] (a : K → ℝ) (ha : ∀ D, 0 ≤ a D) (N : ℝ)
    (hc : ∀ D, ((Finset.univ.filter fun y => E y = D ∧ P y).card : ℝ) ≤ N) :
    (∑ y, if P y then a (E y) else 0) ≤ N * ∑ D, a D := by
  rw [← Finset.sum_filter]
  rw [← Finset.sum_fiberwise (Finset.univ.filter P) E]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro D _
  have he : ((Finset.univ.filter P).filter fun y => E y = D) =
      Finset.univ.filter (fun y => E y = D ∧ P y) := by
    ext y
    simp [and_comm]
  rw [he]
  have hf : ∀ y ∈ Finset.univ.filter (fun y => E y = D ∧ P y), a (E y) = a D := by
    intro y hy
    rw [(Finset.mem_filter.mp hy).2.1]
  rw [Finset.sum_congr rfl hf, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (hc D) (ha D)

/-- For a fixed displacement the square sum of both endpoint weights is
controlled by the two crossing counts. -/
theorem crossing_square_sum {I K : Type*} [Fintype I] [AddCommGroup I] [Fintype K]
    [DecidableEq K]
    (E : I → K) (a : K → ℝ) (u : I) (N : ℝ)
    (hc₁ : ∀ D, ((Finset.univ.filter fun y => E y = D ∧ E (y + u) ≠ D).card : ℝ) ≤ N)
    (hc₂ : ∀ D, ((Finset.univ.filter fun y => E y = D ∧ E (y - u) ≠ D).card : ℝ) ≤ N) :
    (∑ y, (if E y ≠ E (y + u) then a (E y) + a (E (y + u)) else 0) ^ 2) ≤
      4 * N * ∑ D, a D ^ 2 := by
  have h₁ := restricted_fibre_sum E (fun y => E y ≠ E (y + u)) (fun D => a D ^ 2)
    (fun _ => sq_nonneg _) N (fun D => by
      have he : (Finset.univ.filter fun y => E y = D ∧ E y ≠ E (y + u)) =
          Finset.univ.filter (fun y => E y = D ∧ E (y + u) ≠ D) := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor <;> rintro ⟨rfl, h⟩ <;> exact ⟨rfl, Ne.symm h⟩
      exact (congrArg (fun s : Finset I => (s.card : ℝ)) he).le.trans (hc₁ D))
  have h₂ := restricted_fibre_sum E (fun y => E y ≠ E (y - u)) (fun D => a D ^ 2)
    (fun _ => sq_nonneg _) N (fun D => by
      have he : (Finset.univ.filter fun y => E y = D ∧ E y ≠ E (y - u)) =
          Finset.univ.filter (fun y => E y = D ∧ E (y - u) ≠ D) := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor <;> rintro ⟨rfl, h⟩ <;> exact ⟨rfl, Ne.symm h⟩
      exact (congrArg (fun s : Finset I => (s.card : ℝ)) he).le.trans (hc₂ D))
  have hshift : (∑ y, if E y ≠ E (y + u) then a (E (y + u)) ^ 2 else 0) =
      ∑ y, if E y ≠ E (y - u) then a (E y) ^ 2 else 0 := by
    refine Fintype.sum_equiv (Equiv.addRight u) _ _ (fun y => ?_)
    simp [ne_comm]
  calc
    _ ≤ ∑ y, 2 * ((if E y ≠ E (y + u) then a (E y) ^ 2 else 0) +
        (if E y ≠ E (y + u) then a (E (y + u)) ^ 2 else 0)) := by
      apply Finset.sum_le_sum
      intro y _
      by_cases h : E y ≠ E (y + u)
      · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h]
        nlinarith [sq_nonneg (a (E y) - a (E (y + u)))]
      · simp [h]
    _ = 2 * ((∑ y, if E y ≠ E (y + u) then a (E y) ^ 2 else 0) +
        (∑ y, if E y ≠ E (y - u) then a (E y) ^ 2 else 0)) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, hshift]
    _ ≤ 2 * (N * (∑ D, a D ^ 2) + N * (∑ D, a D ^ 2)) :=
      mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by norm_num)
    _ = _ := by ring

/-- A weighted sum of nonnegative vectors has the counting norm of each
vector added with its weight. -/
theorem counting_triangle {I U : Type*} [Fintype I] [Fintype U]
    (w : U → ℝ) (hw : ∀ u, 0 ≤ w u) (f : U → I → ℝ) :
    Real.sqrt (∑ x, (∑ u, w u * f u x) ^ 2) ≤
      ∑ u, w u * Real.sqrt (∑ x, f u x ^ 2) := by
  have hn (v : I → ℝ) : ‖WithLp.toLp 2 v‖ = Real.sqrt (∑ i, v i ^ 2) := by
    rw [PiLp.norm_eq_of_L2]
    simp only [Real.norm_eq_abs, sq_abs]
  calc
    _ = ‖∑ u, w u • WithLp.toLp 2 (f u)‖ := by
      rw [← hn]
      congr 1
      apply WithLp.ofLp_injective 2
      ext x
      simp [WithLp.ofLp_sum]
    _ ≤ ∑ u, ‖w u • WithLp.toLp 2 (f u)‖ := norm_sum_le _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro u _
      rw [norm_smul, Real.norm_of_nonneg (hw u), hn]

end SigmaModel.CostFixedPrediction
