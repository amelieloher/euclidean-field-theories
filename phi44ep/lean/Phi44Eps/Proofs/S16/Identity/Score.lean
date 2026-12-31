module

public import Phi44Eps.Statements.Foundations.FndB.FormDomain
public import Mathlib.Analysis.Matrix.Order
import Phi44Eps.Proofs.Foundations.Forced.Calculus
import Phi44Eps.Proofs.Foundations.GaussianParts.Standard
import Phi44Eps.Proofs.S16.Laws.Matrices

/-!
# The quotient of two Gaussian densities

Paper `paper/phi44eps.tex`, lines 6330–6341. Let `T = P + Q` with commuting positive definite matrices. The quotient `q` of the density with the covariance `P` and the mean `k` and of the density with the covariance `T`
and the mean `h` is, up to a factor, `exp(½⟨η-h, T⁻¹(η-h)⟩ - ½⟨η-k, P⁻¹(η-k)⟩)`. Its logarithmic gradient is `T⁻¹(η-h) - P⁻¹(η-k) = P⁻¹ζ` with `ζ = k - h - Q T⁻¹(η-h)` (`score_eq`), and since `P⁻¹ - T⁻¹` is positive
definite, `q` and `q |∂ log q|²` are bounded (`exists_bound_quotient`).
-/

public section

open scoped Matrix MatrixOrder

namespace Phi44Eps.Proofs.TwoScale

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- `P⁻¹ζ = T⁻¹(η-h) - P⁻¹(η-k)` (line 6335). -/
theorem score_eq {P Q T : Matrix X X ℝ} (hP : IsUnit P.det) (hT : IsUnit T.det) (h : T = P + Q) (a b η : X → ℝ) :
    P⁻¹ *ᵥ (b - a - (Q * T⁻¹) *ᵥ (η - a)) = T⁻¹ *ᵥ (η - a) - P⁻¹ *ᵥ (η - b) := by
  have h1 : P⁻¹ * (Q * T⁻¹) = P⁻¹ - T⁻¹ := by
    have h2 : Q = T - P := by rw [h, add_sub_cancel_left]
    rw [h2, Matrix.sub_mul, Matrix.mul_nonsing_inv _ hT, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hP, Matrix.one_mul]
  rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, h1, Matrix.sub_mulVec]
  simp only [Matrix.mulVec_sub]
  abel

/-- `P⁻¹ - T⁻¹ = P⁻¹ Q T⁻¹` is positive definite. -/
theorem posDef_inv_sub {P Q T : Matrix X X ℝ} (hP : P.PosDef) (hQ : Q.PosDef) (hT : T.PosDef) (h : T = P + Q) (hPQ : Commute P Q) : (P⁻¹ - T⁻¹).PosDef := by
  have uP := ObsLaws.isUnit_det hP
  have uT := ObsLaws.isUnit_det hT
  have hQT : Commute Q T := h ▸ hPQ.symm.add_right (Commute.refl Q)
  have hPT : Commute P T := h ▸ (Commute.refl P).add_right hPQ
  have c1 : Commute P⁻¹ Q := ObsLaws.commute_inv uP hPQ
  have c2 : Commute T⁻¹ (P⁻¹ * Q) := ObsLaws.commute_inv uT ((ObsLaws.commute_inv uP hPT).symm.mul_right hQT.symm)
  have e : P⁻¹ - T⁻¹ = P⁻¹ * Q * T⁻¹ := by
    have h2 : Q = T - P := by rw [h, add_sub_cancel_left]
    rw [Matrix.mul_assoc, h2, Matrix.sub_mul, Matrix.mul_nonsing_inv _ uT, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ uP, Matrix.one_mul]
  have hs : (P⁻¹ * Q * T⁻¹).PosSemidef :=
    ObsLaws.posSemidef_mul_of_commute (ObsLaws.posSemidef_mul_of_commute hP.inv.posSemidef hQ.posSemidef c1) hT.inv.posSemidef c2.symm
  rw [e]
  exact hs.posDef_iff_isUnit.2 ((hP.inv.isUnit.mul hQ.isUnit).mul hT.inv.isUnit)

omit [DecidableEq X] in
private theorem normSq_le_norm (v : X → ℝ) : normSq v ≤ Fintype.card X * ‖v‖ ^ 2 := by
  have h1 (x : X) : v x ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm v x) 2
  exact (Finset.sum_le_sum fun x _ => h1 x).trans_eq (by simp)

omit [DecidableEq X] in
/-- A Gaussian function with a quadratic factor is bounded. -/
private theorem exists_bound_gauss {A : Matrix X X ℝ} (hA : A.PosDef) (a : X → ℝ) (c₀ : ℝ) : ∃ K : ℝ, ∀ w : X → ℝ,
    Real.exp (c₀ + a ⬝ᵥ w - 1 / 2 * (w ⬝ᵥ (A *ᵥ w))) * (1 + normSq (a - A *ᵥ w)) ≤ K := by
  obtain ⟨c, hc, hcA⟩ := Forced.quad_coercive hA
  let L : (X → ℝ) →L[ℝ] (X → ℝ) := A.mulVecLin.toContinuousLinearMap
  let s : ℝ := ∑ x, |a x|
  let m : ℝ := Fintype.card X
  have hs : 0 ≤ s := Finset.sum_nonneg fun x _ => abs_nonneg _
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have h1 (w : X → ℝ) : normSq (a - A *ᵥ w) ≤ m * (2 * ‖a‖ ^ 2 + 2 * ‖L‖ ^ 2 * ‖w‖ ^ 2) := by
    refine (normSq_le_norm _).trans (mul_le_mul_of_nonneg_left ?_ hm)
    have h2 : ‖A *ᵥ w‖ ≤ ‖L‖ * ‖w‖ := L.le_opNorm w
    have h3 : ‖a - A *ᵥ w‖ ≤ ‖a‖ + ‖L‖ * ‖w‖ := (norm_sub_le _ _).trans (by gcongr)
    calc ‖a - A *ᵥ w‖ ^ 2 ≤ (‖a‖ + ‖L‖ * ‖w‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h3 2
      _ ≤ _ := by nlinarith only [sq_nonneg (‖a‖ - ‖L‖ * ‖w‖)]
  refine ⟨Real.exp (c₀ + s ^ 2 / c) * (1 + m * (2 * ‖a‖ ^ 2) + m * (2 * ‖L‖ ^ 2) * (4 / c)), fun w => ?_⟩
  set r := ‖w‖ with hr
  have h4 : a ⬝ᵥ w ≤ s * r := (le_abs_self _).trans (GaussianParts.abs_dotProduct_le a w)
  have h5 : c₀ + a ⬝ᵥ w - 1 / 2 * (w ⬝ᵥ (A *ᵥ w)) ≤ c₀ + s ^ 2 / c + -(c / 4 * r ^ 2) := by
    have h6 : s * r ≤ s ^ 2 / c + c / 4 * r ^ 2 := by
      have h7 : s ^ 2 / c + c / 4 * r ^ 2 - s * r = (s - c / 2 * r) ^ 2 / c := by
        field_simp
        ring
      linarith only [h7, div_nonneg (sq_nonneg (s - c / 2 * r)) hc.le]
    linarith only [h4, h6, hcA w]
  have h8 : Real.exp (-(c / 4 * r ^ 2)) * r ^ 2 ≤ 4 / c := by
    have h9 := Real.add_one_le_exp (c / 4 * r ^ 2)
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
    have h10 : r ^ 2 = c / 4 * r ^ 2 * (4 / c) := by field_simp
    calc r ^ 2 = c / 4 * r ^ 2 * (4 / c) := h10
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [h9]) (by positivity)
  have h11 : Real.exp (-(c / 4 * r ^ 2)) ≤ 1 := Real.exp_le_one_iff.2 (by
    have : 0 ≤ c / 4 * r ^ 2 := by positivity
    linarith only [this])
  have hn : 0 ≤ normSq (a - A *ᵥ w) := Finset.sum_nonneg fun x _ => sq_nonneg _
  calc _ ≤ Real.exp (c₀ + s ^ 2 / c + -(c / 4 * r ^ 2)) * (1 + m * (2 * ‖a‖ ^ 2 + 2 * ‖L‖ ^ 2 * r ^ 2)) :=
        mul_le_mul (Real.exp_le_exp.2 h5) (by linarith only [h1 w]) (by linarith only [hn]) (Real.exp_pos _).le
    _ = Real.exp (c₀ + s ^ 2 / c) * (Real.exp (-(c / 4 * r ^ 2)) * (1 + m * (2 * ‖a‖ ^ 2)) + m * (2 * ‖L‖ ^ 2) * (Real.exp (-(c / 4 * r ^ 2)) * r ^ 2)) := by
        rw [Real.exp_add]
        ring
    _ ≤ Real.exp (c₀ + s ^ 2 / c) * (1 * (1 + m * (2 * ‖a‖ ^ 2)) + m * (2 * ‖L‖ ^ 2) * (4 / c)) := by gcongr
    _ = _ := by ring

/-- The quotient of the densities and its product with the square of the logarithmic gradient are bounded (line 6341). -/
theorem exists_bound_quotient {P Q T : Matrix X X ℝ} (hP : P.PosDef) (hQ : Q.PosDef) (hT : T.PosDef) (h : T = P + Q) (hPQ : Commute P Q) (a b : X → ℝ) (c₀ : ℝ) : ∃ K : ℝ, ∀ η : X → ℝ,
    Real.exp (c₀ + 1 / 2 * ((η - a) ⬝ᵥ (T⁻¹ *ᵥ (η - a))) - 1 / 2 * ((η - b) ⬝ᵥ (P⁻¹ *ᵥ (η - b)))) * (1 + normSq (T⁻¹ *ᵥ (η - a) - P⁻¹ *ᵥ (η - b))) ≤ K := by
  obtain ⟨K, hK⟩ := exists_bound_gauss (posDef_inv_sub hP hQ hT h hPQ) (T⁻¹ *ᵥ (b - a)) (c₀ + 1 / 2 * ((b - a) ⬝ᵥ (T⁻¹ *ᵥ (b - a))))
  refine ⟨K, fun η => le_of_eq_of_le ?_ (hK (η - b))⟩
  obtain ⟨w, rfl⟩ : ∃ w, η = w + b := ⟨η - b, (sub_add_cancel η b).symm⟩
  have e : w + b - a = w + (b - a) := add_sub_assoc _ _ _
  rw [add_sub_cancel_right, e]
  congr 2
  · have hs := Forced.quad_symm hT.inv (b - a) w
    simp only [Matrix.mulVec_add, Matrix.sub_mulVec, add_dotProduct, dotProduct_add, dotProduct_sub, dotProduct_comm (T⁻¹ *ᵥ (b - a)) w, hs]
    ring
  · congr 1
    rw [Matrix.mulVec_add, Matrix.sub_mulVec]
    abel

end Phi44Eps.Proofs.TwoScale
