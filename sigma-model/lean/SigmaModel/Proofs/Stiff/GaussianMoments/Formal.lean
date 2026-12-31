module

public import SigmaModel.Proofs.Drift.FiniteStability.Gaussian

/-! # Normalized Gaussian moments through order two (GaussianMoments, P2:L2724).
Gaussian integration by parts uses `Bg.WickStep.proof` from L2513 and L2571.
-/

public section

open MeasureTheory Finset Matrix MvPolynomial

namespace SigmaModel.GaussianMoments

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

local notation "mean" => DriftFiniteStabilityAux.polyMean

private def center (B : Matrix ι ι ℝ) (P : MvPolynomial ι ℝ) : MvPolynomial ι ℝ :=
  P - C (mean B P)

private theorem mean_C (B : Matrix ι ι ℝ) (c : ℝ) : mean B (C c) = c := by
  simp [DriftFiniteStabilityAux.polyMean_apply]

private theorem mean_mul_C (B : Matrix ι ι ℝ) (P : MvPolynomial ι ℝ) (c : ℝ) :
    mean B (P * C c) = c * mean B P := by
  simp [DriftFiniteStabilityAux.polyMean_apply, mul_comm, integral_const_mul]

private theorem mean_center (B : Matrix ι ι ℝ) (P : MvPolynomial ι ℝ) :
    mean B (center B P) = 0 := by
  simp [center, mean_C]

private theorem center_transfer (B : Matrix ι ι ℝ) (P Q : MvPolynomial ι ℝ) :
    mean B (P * center B Q) = mean B (center B P * Q) := by
  simp [center, mul_sub, sub_mul, mean_mul_C, mul_comm (C (mean B P)) Q,
    mul_comm (mean B P) (mean B Q)]

private def weight (B : Matrix ι ι ℝ) (U V : MvPolynomial ι ℝ) (t : ℝ) :
    ℕ → MvPolynomial ι ℝ
  | 0 => 1
  | 1 => 1 - C t * center B U
  | _ + 2 => 1 - C t * center B U +
      C (t^2) * center B (C (1/2) * center B U ^ 2 - V)

/-- Gaussian expectation with the normalized, truncated perturbation weight. -/
def approximation (B : Matrix ι ι ℝ) (U V : MvPolynomial ι ℝ) (t : ℝ) (q : ℕ) :
    MvPolynomial ι ℝ →ₗ[ℝ] ℝ :=
  (mean B).comp (LinearMap.mulRight ℝ (weight B U V t q))

theorem approximation_one (B : Matrix ι ι ℝ) (U V : MvPolynomial ι ℝ) (t : ℝ) (q : ℕ) :
    approximation B U V t q 1 = 1 := by
  cases q with
  | zero => simp [approximation, weight, DriftFiniteStabilityAux.polyMean_one]
  | succ q =>
    cases q <;>
      simp only [approximation, LinearMap.comp_apply, LinearMap.mulRight_apply, one_mul, weight,
        map_add, map_sub, DriftFiniteStabilityAux.polyMean_one, mul_comm (C t),
        mul_comm (C (t^2)), mean_mul_C, mean_center, mul_zero, sub_zero, add_zero]

private theorem pderiv_center (B : Matrix ι ι ℝ) (P : MvPolynomial ι ℝ) (j : ι) :
    pderiv j (center B P) = pderiv j P := by
  simp [center]

private theorem weight_deriv_one (B : Matrix ι ι ℝ) (U V : MvPolynomial ι ℝ)
    (t : ℝ) (j : ι) :
    pderiv j (weight B U V t 1) = -(C t * pderiv j U) := by
  simp [weight, Derivation.leibniz, pderiv_center]

private theorem weight_deriv_two (B : Matrix ι ι ℝ) (U V : MvPolynomial ι ℝ)
    (t : ℝ) (j : ι) :
    pderiv j (weight B U V t 2) =
      -(C t * (weight B U V t 1 * pderiv j U)) - C (t^2) * pderiv j V := by
  have hhalf : (C (1/2 : ℝ) : MvPolynomial ι ℝ) + C (1/2) = 1 := by
    rw [← map_add]
    norm_num
  have hone : pderiv j (1 : MvPolynomial ι ℝ) = 0 := by simp
  simp only [weight, map_add, map_sub, Derivation.leibniz, smul_eq_mul, pderiv_C,
    mul_zero, add_zero, hone, zero_sub, pderiv_center, pow_two, map_mul]
  linear_combination C t ^ 2 * center B U * pderiv j U * hhalf

private theorem gaussian_step (B : Matrix ι ι ℝ) (hB : B.PosSemidef)
    (P W : MvPolynomial ι ℝ) (i : ι) :
    mean B (X i * P * W) =
      ∑ j, B i j * (mean B (pderiv j P * W) + mean B (P * pderiv j W)) := by
  rw [mul_assoc]
  have h := (Bg.WickStep.proof B i (P * W) hB).2
  have he : mean B (X i * (P * W)) =
      ∑ j, B i j * mean B (pderiv j (P * W)) := by
    simpa only [DriftFiniteStabilityAux.polyMean_apply, eval_mul, eval_X] using h
  rw [he]
  simp only [Derivation.leibniz, smul_eq_mul, map_add, mul_comm W, add_comm]

theorem approximation_step_zero (B : Matrix ι ι ℝ) (hB : B.PosSemidef)
    (U V : MvPolynomial ι ℝ) (t : ℝ) (P : MvPolynomial ι ℝ) (i : ι) :
    approximation B U V t 0 (X i * P) =
      ∑ j, B i j * approximation B U V t 0 (pderiv j P) := by
  simpa [approximation, weight] using gaussian_step B hB P 1 i

theorem approximation_step_one (B : Matrix ι ι ℝ) (hB : B.PosSemidef)
    (U V : MvPolynomial ι ℝ) (t : ℝ) (P : MvPolynomial ι ℝ) (i : ι) :
    approximation B U V t 1 (X i * P) =
      ∑ j, B i j * (approximation B U V t 1 (pderiv j P) -
        t * approximation B U V t 0 (P * pderiv j U)) := by
  simp only [approximation, LinearMap.comp_apply, LinearMap.mulRight_apply]
  rw [gaussian_step B hB]
  apply sum_congr rfl
  intro j _
  rw [weight_deriv_one, mul_neg, map_neg, ← mul_assoc,
    mul_comm P (C t), mul_assoc, mul_comm (C t), mean_mul_C, sub_eq_add_neg,
    weight, mul_one]

theorem approximation_step_two (B : Matrix ι ι ℝ) (hB : B.PosSemidef)
    (U V : MvPolynomial ι ℝ) (t : ℝ) (P : MvPolynomial ι ℝ) (i : ι) :
    approximation B U V t 2 (X i * P) =
      ∑ j, B i j * (approximation B U V t 2 (pderiv j P) -
        t * approximation B U V t 1 (P * pderiv j U) -
        t^2 * approximation B U V t 0 (P * pderiv j V)) := by
  simp only [approximation, LinearMap.comp_apply, LinearMap.mulRight_apply]
  rw [gaussian_step B hB]
  apply sum_congr rfl
  intro j _
  have h (c : ℝ) (R : MvPolynomial ι ℝ) : mean B (P * (C c * R)) = c * mean B (P * R) := by
    rw [mul_left_comm, mul_comm (C c), mean_mul_C]
  have h0 : weight B U V t 0 = 1 := rfl
  simp only [weight_deriv_two, mul_sub, map_sub, mul_neg, map_neg, h, h0, mul_one]
  rw [mul_comm (weight B U V t 1), ← mul_assoc]
  ring

theorem approximation_formula (B : Matrix ι ι ℝ) (U V P : MvPolynomial ι ℝ) (t : ℝ) :
    let γ := Bg.gaussianCoords 0 B
    let f := fun y => P.eval y - ∫ z, P.eval z ∂γ
    let s := fun y => U.eval y - ∫ z, U.eval z ∂γ
    approximation B U V t 2 P = (∫ y, P.eval y ∂γ) - t * (∫ y, f y * s y ∂γ) +
      t^2 * ((∫ y, f y * s y ^ 2 ∂γ) / 2 - ∫ y, f y * V.eval y ∂γ) := by
  dsimp only [approximation, LinearMap.comp_apply, LinearMap.mulRight_apply, weight]
  conv_lhs => simp only [mul_add, mul_sub, mul_one, map_add, map_sub]
  have h (c : ℝ) (R : MvPolynomial ι ℝ) : mean B (P * (C c * R)) = c * mean B (P * R) := by
    rw [mul_left_comm, mul_comm (C c), mean_mul_C]
  have hc : mean B (P * center B U) = mean B (center B P * center B U) := by
    rw [center_transfer B P U]
    conv_rhs =>
      rw [show center B U = U - C (mean B U) from rfl, mul_sub, map_sub, mean_mul_C,
        mean_center, mul_zero, sub_zero]
  rw [h, h, hc, center_transfer B P (C (1/2) * center B U ^ 2 - V)]
  rw [mul_sub, map_sub, mul_left_comm, mul_comm (C (1/2)), mean_mul_C]
  have ha : mean B (center B P * center B U) =
      ∫ y, (P.eval y - mean B P) * (U.eval y - mean B U) ∂Bg.gaussianCoords 0 B := by
    simp only [DriftFiniteStabilityAux.polyMean_apply, center, eval_mul, eval_sub, eval_C]
  have hb : mean B (center B P * center B U ^ 2) =
      ∫ y, (P.eval y - mean B P) * (U.eval y - mean B U)^2 ∂Bg.gaussianCoords 0 B := by
    simp only [DriftFiniteStabilityAux.polyMean_apply, center, eval_mul, eval_sub, eval_C,
      eval_pow]
  have hd : mean B (center B P * V) =
      ∫ y, (P.eval y - mean B P) * V.eval y ∂Bg.gaussianCoords 0 B := by
    simp only [DriftFiniteStabilityAux.polyMean_apply, center, eval_mul, eval_sub, eval_C]
  rw [ha, hb, hd]
  simp only [DriftFiniteStabilityAux.polyMean_apply]
  ring

end

end SigmaModel.GaussianMoments
