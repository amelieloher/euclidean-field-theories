module

public import SigmaModel.Proofs.Exp.WeightFactor.SmoothMatrix

/-! # Uniform perturbation of the restricted window precision (L7073–L7078). -/

public section

namespace SigmaModel.WeightFactor

open scoped Matrix Matrix.Norms.Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The identity plus a contraction is nonsingular. -/
theorem one_add_unit (U : Matrix ι ι ℝ) (hU : ‖U‖ ≤ 1/4) : IsUnit (1+U) := by
  have h : ‖-U‖ < 1 := by simpa only [norm_neg] using hU.trans_lt (by norm_num)
  simpa only [sub_neg_eq_add] using isUnit_one_sub_of_norm_lt_one h

/-- The inverse of identity plus a contraction is uniformly bounded. -/
theorem one_add_inverse_bound (U : Matrix ι ι ℝ) (hU : ‖U‖ ≤ 1/4) : ‖(1+U)⁻¹‖ ≤ 2 := by
  classical
  rcases isEmpty_or_nonempty ι with hi|hi
  · let _ : IsEmpty ι := hi
    have h : (1+U)⁻¹ = (0 : Matrix ι ι ℝ) := Subsingleton.elim _ _
    simp [h]
  · let _ : Nonempty ι := hi
    let J := (1+U)⁻¹
    have hu := (Matrix.isUnit_iff_isUnit_det _).mp (one_add_unit U hU)
    have he : J + U*J = 1 := by
      calc
        J+U*J = (1+U)*J := by rw [add_mul,one_mul]
        _ = 1 := Matrix.mul_nonsing_inv _ hu
    have hj : J = 1-U*J := eq_sub_of_add_eq he
    have hn : ‖J‖ ≤ 1 + (1/4 : ℝ)*‖J‖ := calc
      _ = ‖(1:Matrix ι ι ℝ)-U*J‖ := congrArg norm hj
      _ ≤ ‖(1:Matrix ι ι ℝ)‖ + ‖U*J‖ := norm_sub_le _ _
      _ ≤ 1 + (1/4 : ℝ)*‖J‖ := by
        rw [norm_one]
        exact add_le_add le_rfl ((norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right hU (norm_nonneg _)))
    change ‖J‖ ≤ 2
    linarith

/-- A resolvent identity gives a uniform entry-free inverse difference. -/
theorem one_add_inverse_difference (U V : Matrix ι ι ℝ)
    (hU : ‖U‖ ≤ 1/4) (hV : ‖V‖ ≤ 1/4) :
    ‖(1+U)⁻¹-(1+V)⁻¹‖ ≤ 4*‖U-V‖ := by
  let J := (1+U)⁻¹
  let J' := (1+V)⁻¹
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp (one_add_unit U hU)
  have hv := (Matrix.isUnit_iff_isUnit_det _).mp (one_add_unit V hV)
  have he : J-J' = J*(V-U)*J' := by
    have hUV : V-U = (1+V)-(1+U) := by abel
    rw [hUV,mul_sub,sub_mul,Matrix.mul_assoc J (1+V) J',
      Matrix.mul_nonsing_inv _ hv,mul_one,Matrix.nonsing_inv_mul _ hu,one_mul]
  change ‖J-J'‖ ≤ _
  rw [he]
  have h₁ := one_add_inverse_bound U hU
  have h₂ := one_add_inverse_bound V hV
  calc
    _ ≤ ‖J*(V-U)‖*‖J'‖ := norm_mul_le _ _
    _ ≤ (‖J‖*‖V-U‖)*‖J'‖ :=
      mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ (2*‖V-U‖)*2 := mul_le_mul (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)) h₂
      (norm_nonneg _) (by positivity)
    _ = _ := by rw [norm_sub_rev]; ring

/-- Perturb the restricted precision and the defect before taking the corrected precision. -/
theorem corrected_difference (A D U V : Matrix ι ι ℝ) {B e : ℝ}
    (_hB : 0 ≤ B) (he : 0 ≤ e)
    (hA : ‖A‖ ≤ B) (hD : ‖D‖ ≤ B) (hAD : ‖A-D‖ ≤ e)
    (hU : ‖U‖ ≤ 1/4) (hV : ‖V‖ ≤ 1/4) (hUV : ‖U-V‖ ≤ e) :
    ‖(1+U)⁻¹*A‖ ≤ 2*B ∧ ‖(1+V)⁻¹*D‖ ≤ 2*B ∧
      ‖(1+U)⁻¹*A-(1+V)⁻¹*D‖ ≤ (4*B+2)*e := by
  refine ⟨(norm_mul_le _ _).trans (mul_le_mul (one_add_inverse_bound U hU) hA
    (norm_nonneg _) (by norm_num)),(norm_mul_le _ _).trans
      (mul_le_mul (one_add_inverse_bound V hV) hD (norm_nonneg _) (by norm_num)),?_⟩
  have heq : (1+U)⁻¹*A-(1+V)⁻¹*D =
      ((1+U)⁻¹-(1+V)⁻¹)*A+(1+V)⁻¹*(A-D) := by noncomm_ring
  rw [heq]
  calc
    _ ≤ _ := norm_add_le _ _
    _ ≤ (4*e)*B+2*e := add_le_add
      ((norm_mul_le _ _).trans (mul_le_mul
        ((one_add_inverse_difference U V hU hV).trans (by gcongr)) hA
        (norm_nonneg _) (by positivity))) ((norm_mul_le _ _).trans
          (mul_le_mul (one_add_inverse_bound V hV) hAD (norm_nonneg _) (by norm_num)))
    _ = _ := by ring

end SigmaModel.WeightFactor
