module

public import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Geometric difference estimates in a normed algebra (L7071–L7078). -/

public section

namespace SigmaModel.WeightFactor

variable {A : Type*} [NormedRing A]

/-- A contraction has a summable power-difference majorant. -/
theorem contraction_power_difference (X Y : A) (hX : ‖X‖ ≤ 1/4) (hY : ‖Y‖ ≤ 1/4)
    (k : ℕ) : ‖X^(k+1) - Y^(k+1)‖ ≤ (1/2 : ℝ)^k * ‖X-Y‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have he : X^(k+1+1)-Y^(k+1+1) =
        X^(k+1)*(X-Y)+(X^(k+1)-Y^(k+1))*Y := by
      rw [pow_succ X (k+1),pow_succ Y (k+1)]
      noncomm_ring
    rw [he]
    calc
      _ ≤ ‖X^(k+1)*(X-Y)‖ + ‖(X^(k+1)-Y^(k+1))*Y‖ := norm_add_le _ _
      _ ≤ (1/4 : ℝ)^(k+1)*‖X-Y‖ + ((1/2 : ℝ)^k*‖X-Y‖)*(1/4) := by
        apply add_le_add
        · exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
            ((norm_pow_le' _ (by omega)).trans
              (pow_le_pow_left₀ (norm_nonneg _) hX _)) (norm_nonneg _))
        · exact (norm_mul_le _ _).trans (mul_le_mul ih hY (norm_nonneg _) (by positivity))
      _ ≤ _ := by
        have hp : (1/4 : ℝ)^k ≤ (1/2 : ℝ)^k := by
          exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
        rw [pow_succ, pow_succ]
        nlinarith [mul_le_mul_of_nonneg_right hp (norm_nonneg (X-Y))]

/-- A product perturbation retains a single difference factor. -/
theorem norm_mul_difference (X Y U V : A) :
    ‖X*U-Y*V‖ ≤ ‖X-Y‖*‖U‖ + ‖Y‖*‖U-V‖ := by
  have he : X*U-Y*V = (X-Y)*U+Y*(U-V) := by noncomm_ring
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))

end SigmaModel.WeightFactor

