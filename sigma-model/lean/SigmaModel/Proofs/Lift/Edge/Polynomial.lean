module

public import SigmaModel.Proofs.Lift.FlatCost.PolynomialNorm

/-! Weighted polynomial evaluation for LiftOneEdge (L4026, L4044–L4048). -/

public section

namespace SigmaModel.LiftEdge

open MvPolynomial

/-- Weighted absolute coefficient sums control polynomial evaluation in a weighted box. -/
theorem eval_bound {I : Type*} (P : MvPolynomial I ℝ) (v w : I → ℝ)
    {C : ℝ} (hC : 1 ≤ C) (hw : ∀ i, 0 ≤ w i)
    (hv : ∀ i, |v i| ≤ C * w i) (d : ℕ) (hd : P.totalDegree ≤ d) :
    |P.eval v| ≤ C ^ d * liftPolyNorm w P := by
  classical
  conv_lhs => rw [← P.support_sum_monomial_coeff]
  rw [map_sum]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  unfold liftPolyNorm
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun m hm => ?_
  rw [eval_monomial, abs_mul, Finsupp.prod, Finset.abs_prod]
  simp_rw [abs_pow]
  calc
    _ ≤ |P.coeff m| * ∏ i ∈ m.support, (C * w i) ^ m i :=
      mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
        (fun _ _ => by positivity) (fun i _ => pow_le_pow_left₀ (abs_nonneg _) (hv i) _))
        (abs_nonneg _)
    _ = C ^ (∑ i ∈ m.support, m i) * (|P.coeff m| * m.prod (fun i e => w i ^ e)) := by
      simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finsupp.prod]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC ((le_totalDegree hm).trans hd))
      (mul_nonneg (abs_nonneg _) (Finset.prod_nonneg fun i _ => pow_nonneg (hw i) _))

end SigmaModel.LiftEdge
