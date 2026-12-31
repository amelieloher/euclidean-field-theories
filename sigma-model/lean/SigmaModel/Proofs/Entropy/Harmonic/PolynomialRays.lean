module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Tactic.Ring

/-! # Homogeneous evaluation and leading terms on rays (P2:L5388–5390). -/

public section

open MvPolynomial Finset Set

namespace SigmaModel.EntropyHarmonic

/-- Evaluation of a homogeneous polynomial along a scalar ray. -/
theorem eval_scale {ι : Type*} {P : MvPolynomial ι ℝ} {d : ℕ}
    (hP : P.IsHomogeneous d) (r : ℝ) (x : ι → ℝ) :
    eval (fun i => r * x i) P = r ^ d * eval x P := by
  classical
  conv_lhs => rw [← P.support_sum_monomial_coeff]
  conv_rhs => rw [← P.support_sum_monomial_coeff]
  simp only [map_sum, eval_monomial, mul_sum]
  apply sum_congr rfl
  intro s hs
  rw [Finsupp.prod, Finsupp.prod]
  simp_rw [mul_pow, prod_mul_distrib]
  rw [Finset.prod_pow_eq_pow_sum, ← hP.degree_eq_sum_deg_support hs]
  ring

/-- A leading homogeneous component inherits a sign on any positive ray. -/
theorem leading_nonpos {ι : Type*} (P : MvPolynomial ι ℝ) (x : ι → ℝ)
    (h : ∀ t : ℝ, 0 < t → eval (fun i => t * x i) P ≤ 0) :
    eval x (homogeneousComponent P.totalDegree P) ≤ 0 := by
  classical
  let d := P.totalDegree
  let f (t : ℝ) := ∑ j ∈ range (d + 1), t ^ (d - j) * eval x (homogeneousComponent j P)
  have hf : Continuous f := by unfold f; fun_prop
  have hf0 : f 0 = eval x (homogeneousComponent d P) := by
    unfold f
    rw [sum_eq_single d]
    · simp
    · intro j hj hne
      have : d - j ≠ 0 := by have := mem_range.mp hj; omega
      simp [zero_pow this]
    · simp
  have hs (t : ℝ) (ht : 0 < t) : f t ≤ 0 := by
    have he : t ^ d * eval (fun i => t⁻¹ * x i) P = f t := by
      conv_lhs => rw [← sum_homogeneousComponent P]
      simp only [map_sum, mul_sum, f]
      apply sum_congr rfl
      intro j hj
      rw [eval_scale (homogeneousComponent_isHomogeneous j P)]
      have hjd : j ≤ d := by have := mem_range.mp hj; omega
      rw [← mul_assoc, inv_pow, ← pow_sub₀ t ht.ne' hjd]
    rw [← he]
    exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg ht.le _) (h _ (inv_pos.mpr ht))
  rw [← hf0]
  have hclosed : IsClosed {t : ℝ | f t ≤ 0} := isClosed_le hf continuous_const
  have hsub : Ioi (0 : ℝ) ⊆ {t : ℝ | f t ≤ 0} := fun t ht => hs t ht
  exact hclosed.closure_subset_iff.mpr hsub (by rw [closure_Ioi]; exact le_rfl)

end SigmaModel.EntropyHarmonic
