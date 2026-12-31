module

public import SigmaModel.Proofs.Lift.SourceExpansion.ModelSource

/-!
# Quadratic model and its singular derivative (L4028–L4032)

A symmetric quadratic form is represented by a family of polynomials anchored
at its rows.
-/

public section

open scoped Matrix
namespace SigmaModel.LiftSource

open MvPolynomial

noncomputable section

variable {I : Type*} [Fintype I]

/-- One row of the quadratic polynomial. -/
@[expose] def quadraticRow (H : Matrix I I ℝ) (i : I) : MvPolynomial I ℝ :=
  C (1 / 2 : ℝ) * X i * ∑ j, C (H i j) * X j

/-- The polynomial of half of the quadratic form. -/
@[expose] def quadraticPoly (H : Matrix I I ℝ) : MvPolynomial I ℝ :=
  ∑ i, quadraticRow H i

theorem quadraticRow_degree (H : Matrix I I ℝ) (i : I) :
    (quadraticRow H i).totalDegree ≤ 2 := by
  unfold quadraticRow
  have h : (∑ j, C (H i j) * X j : MvPolynomial I ℝ).totalDegree ≤ 1 := by
    apply totalDegree_finsetSum_le
    intro j _
    exact (LiftFlat.degree_C_mul_le _ _).trans (by simp)
  exact (totalDegree_mul _ _).trans
    (Nat.add_le_add ((LiftFlat.degree_C_mul_le _ _).trans (by simp)) h)

theorem quadraticPoly_degree (H : Matrix I I ℝ) :
    (quadraticPoly H).totalDegree ≤ 2 :=
  LiftFlat.degree_sum_le _ _ _ (fun i _ => quadraticRow_degree H i)

theorem quadraticPoly_eval (H : Matrix I I ℝ) (z : I → ℝ) :
    (quadraticPoly H).eval z = (∑ i, z i * (H *ᵥ z) i) / 2 := by
  simp only [quadraticPoly, quadraticRow, map_sum, map_mul, eval_C, eval_X,
    Matrix.mulVec, dotProduct]
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem quadraticRow_norm (H : Matrix I I ℝ) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (i : I) :
    liftPolyNorm w (quadraticRow H i) ≤ w i / 2 * ∑ j, |H i j| * w j := by
  unfold quadraticRow
  have h₁ := LiftFlat.polyNorm_mul w hw (C (1 / 2 : ℝ) * X i)
    (∑ j, C (H i j) * X j)
  refine h₁.trans ?_
  have h₂ := LiftFlat.polyNorm_C_mul_le w hw (1 / 2) (X i)
  rw [LiftFlat.polyNorm_X, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h₂
  have h₃ := LiftFlat.polyNorm_sum w hw Finset.univ (fun j => C (H i j) * X j)
  have h₄ : liftPolyNorm w (∑ j, C (H i j) * X j) ≤ ∑ j, |H i j| * w j :=
    h₃.trans (Finset.sum_le_sum fun j _ => by
      simpa only [LiftFlat.polyNorm_X] using LiftFlat.polyNorm_C_mul_le w hw (H i j) (X j))
  exact (mul_le_mul h₂ h₄ (LiftFlat.polyNorm_nonneg w hw _) (by positivity [hw i])).trans_eq
    (by ring)

theorem quadraticPoly_pderiv_eval (H : Matrix I I ℝ) (hH : Hᵀ = H) (z : I → ℝ) (i : I) :
    (pderiv i (quadraticPoly H)).eval z = (H *ᵥ z) i := by
  classical
  have hs (x y : I) : H x y = H y x := by
    exact congrFun (congrFun hH y) x
  unfold quadraticPoly quadraticRow
  simp only [map_sum, Derivation.leibniz, pderiv_C, pderiv_X,
    map_add, map_mul, eval_C, eval_X, smul_eq_mul]
  simp only [map_zero, mul_zero, add_zero, Pi.single_apply, apply_ite, map_one,
    mul_one, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have he (x : I) :
      (if x = i then (1 / 2 : ℝ) * z x * H x i + (∑ j, H x j * z j) * (1 / 2)
        else (1 / 2 : ℝ) * z x * H x i) =
      (1 / 2 : ℝ) * z x * H x i + (if x = i then (∑ j, H x j * z j) * (1 / 2) else 0) := by
    by_cases h : x = i <;> simp [h]
  simp_rw [he, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [show (∑ x, (1 / 2 : ℝ) * z x * H x i) = (∑ x, H i x * z x) / 2 by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by rw [hs j i]; ring]
  simp [Matrix.mulVec, dotProduct]
  ring

end
end SigmaModel.LiftSource
