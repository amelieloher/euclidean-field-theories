module

public import SigmaModel.Proofs.Exp.ResidualTerms.Restriction

/-!
# Zero padding the inverse correction (L1604)

The absent coordinates carry the identity in the inverse, and the retained
precision factor kills those coordinates afterwards.
-/

public section

namespace SigmaModel.ResidualWalks

open Classical
open scoped Matrix

variable {J : Type*} [Fintype J] [DecidableEq J]

private theorem mul_pad_one (S : Finset J) (A : Matrix S S ℝ) :
    pad S A * pad S 1 = pad S A := by rw [← pad_mul, mul_one]

theorem unit_one_add_pad (S : Finset J) (U : Matrix S S ℝ) (hu : IsUnit (1 + U)) :
    IsUnit (1 + pad S U) := by
  have h := (Matrix.isUnit_iff_isUnit_det _).mp hu
  let D := (1 + U)⁻¹
  let B := pad S D + 1 - pad S 1
  have he : (1 + pad S U) * B = 1 := by
    have hh : pad S D + pad S U * pad S D = pad S 1 := by
      rw [← pad_mul, ← pad_add]
      congr 1
      calc
        D + U * D = (1 + U) * D := by rw [add_mul, one_mul]
        _ = 1 := Matrix.mul_nonsing_inv _ h
    have H : pad S U * pad S 1 = pad S U := mul_pad_one S U
    dsimp [B]
    rw [add_mul, one_mul, mul_sub, mul_add, mul_one, H]
    calc
      _ = pad S D + pad S U * pad S D + 1 - pad S 1 := by abel
      _ = 1 := by rw [hh]; abel
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  have hd := congrArg Matrix.det he
  rw [Matrix.det_mul, Matrix.det_one] at hd
  exact isUnit_iff_exists_inv.mpr ⟨B.det, hd⟩

theorem pad_inverse_mul (S : Finset J) (U A : Matrix S S ℝ) (hu : IsUnit (1 + U)) :
    pad S ((1 + U)⁻¹ * A) = (1 + pad S U)⁻¹ * pad S A := by
  have h := (Matrix.isUnit_iff_isUnit_det _).mp hu
  have hu' := (Matrix.isUnit_iff_isUnit_det _).mp (unit_one_add_pad S U hu)
  have he : (1 + pad S U) * pad S ((1 + U)⁻¹ * A) = pad S A := by
    rw [add_mul, one_mul, ← pad_mul, ← pad_add]
    congr 1
    calc
      _ = (1 + U) * ((1 + U)⁻¹ * A) := by rw [add_mul, one_mul]
      _ = A := by rw [← mul_assoc, Matrix.mul_nonsing_inv _ h, one_mul]
  rw [← he, Matrix.nonsing_inv_mul_cancel_left _ _ hu']

end SigmaModel.ResidualWalks
