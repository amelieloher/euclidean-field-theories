module

public import SigmaModel.Statements.Drift.FiniteParts2
public import SigmaModel.Proofs.Lift.FlatCost.PolynomialNorm

/-!
# Coefficient bounds for DriftFiniteJetDefects (L2238–2244, L2424–2440)

A finite ordered slot expansion bounds the coefficient norm even when different
slot tuples represent the same monomial.
-/

public section

namespace SigmaModel.DriftJetDefects

open MvPolynomial

noncomputable section

private theorem norm_eq_weight_one {I : Type} (p : MvPolynomial I ℝ) :
    driftPolynomialNorm p = liftPolyNorm (fun _ => 1) p := by
  simp [driftPolynomialNorm, liftPolyNorm, Finsupp.prod]

theorem polynomial_norm_add {I : Type} (p q : MvPolynomial I ℝ) :
    driftPolynomialNorm (p + q) ≤ driftPolynomialNorm p + driftPolynomialNorm q := by
  simp only [norm_eq_weight_one]
  exact LiftFlat.polyNorm_add _ (fun _ => zero_le_one) _ _

/-- Substitute degree-one coordinate polynomials, allowing a coordinate to be pinned to zero. -/
def slotPolynomialWith {I J : Type} [Fintype I] {m : ℕ}
    (a : (Fin m → I) → ℝ) (x : I → MvPolynomial J ℝ) : MvPolynomial J ℝ :=
  ∑ K, C (a K) * ∏ i, x (K i)

theorem eval_slotPolynomialWith {I J : Type} [Fintype I] {m : ℕ}
    (a : (Fin m → I) → ℝ) (x : I → MvPolynomial J ℝ) (z : J → ℝ) :
    (slotPolynomialWith a x).eval z = ∑ K, a K * ∏ i, (x (K i)).eval z := by
  simp [slotPolynomialWith, eval_mul]

theorem slotPolynomialWith_degree {I J : Type} [Fintype I] {m : ℕ}
    (a : (Fin m → I) → ℝ) (x : I → MvPolynomial J ℝ)
    (hx : ∀ i, (x i).totalDegree ≤ 1) : (slotPolynomialWith a x).totalDegree ≤ m := by
  classical
  unfold slotPolynomialWith
  apply totalDegree_finsetSum_le
  intro K _
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  exact (totalDegree_finsetProd _ _).trans
    ((Finset.sum_le_sum fun i _ => hx (K i)).trans_eq (by simp))

theorem slotPolynomialWith_norm {I J : Type} [Fintype I] {m : ℕ}
    (a : (Fin m → I) → ℝ) (x : I → MvPolynomial J ℝ)
    (hx : ∀ i, driftPolynomialNorm (x i) ≤ 1) {B : ℝ} (hB : ∀ K, |a K| ≤ B) :
    driftPolynomialNorm (slotPolynomialWith a x) ≤ (Fintype.card I : ℝ) ^ m * B := by
  classical
  let w : J → ℝ := fun _ => 1
  have hw (j : J) : 0 ≤ w j := zero_le_one
  have hp (K : Fin m → I) : liftPolyNorm w (∏ i, x (K i)) ≤ 1 := by
    have hprod (U : Finset (Fin m)) : liftPolyNorm w (∏ i ∈ U, x (K i)) ≤ 1 := by
      induction U using Finset.induction_on with
      | empty => simp [liftPolyNorm]
      | insert i U hi ih =>
        rw [Finset.prod_insert hi]
        refine (LiftFlat.polyNorm_mul w hw _ _).trans ?_
        have hxi := hx (K i)
        rw [norm_eq_weight_one] at hxi
        exact (mul_le_mul hxi ih (LiftFlat.polyNorm_nonneg w hw _) zero_le_one).trans_eq
          (one_mul _)
    exact hprod Finset.univ
  rw [norm_eq_weight_one]
  unfold slotPolynomialWith
  refine (LiftFlat.polyNorm_sum w hw _ _).trans ?_
  calc
    _ ≤ ∑ K : Fin m → I, B := by
      apply Finset.sum_le_sum
      intro K _
      exact (LiftFlat.polyNorm_C_mul_le w hw _ _).trans
        ((mul_le_of_le_one_right (abs_nonneg _) (hp K)).trans (hB K))
    _ = _ := by simp [Nat.cast_pow]

theorem polynomial_norm_X_le {I : Type} (i : I) :
    driftPolynomialNorm (X i : MvPolynomial I ℝ) = 1 := by
  rw [norm_eq_weight_one, LiftFlat.polyNorm_X]

theorem polynomial_norm_zero {I : Type} :
    driftPolynomialNorm (0 : MvPolynomial I ℝ) = 0 := by
  simp [driftPolynomialNorm]

end

end SigmaModel.DriftJetDefects
