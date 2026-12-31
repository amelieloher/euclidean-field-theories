module

public import SigmaModel.Proofs.Drift.FiniteSide.Hessian

/-!
# Averaging the stiffness test in `DriftFiniteSide`

The translation invariance of the full density permits averaging the
origin of the Hessian sum in L334–L337 before using L2304–L2308.
-/

public section

namespace SigmaModel.DriftFiniteSide

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The pair version of the stiffness test, normalized by the number of possible origins. -/
@[expose] noncomputable def averageResponse (d2 : G → ℝ) (J : G → G → ℝ) : ℝ :=
  -(1 / 4) / Fintype.card G * ∑ x, ∑ y, d2 (y - x) * J x y

theorem averageResponse_eq_row (d2 : G → ℝ) (J : G → G → ℝ)
    (hJ : ∀ x y, J x y = J 0 (y - x)) :
    averageResponse d2 J = -(1 / 4) * ∑ y, d2 y * J 0 y := by
  have hr (x : G) : (∑ y, d2 (y - x) * J x y) = ∑ y, d2 y * J 0 y := by
    simp only [hJ x]
    let f (y : G) := d2 y * J 0 y
    change (∑ y, f (y - x)) = ∑ y, f y
    exact Equiv.sum_comp (Equiv.subRight x) f
  unfold averageResponse
  simp only [hr, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hc : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

theorem averageResponse_abs_le (d2 : G → ℝ) (J : G → G → ℝ) {W B : ℝ}
    (hW : 0 ≤ W) (h : ∀ x y, |d2 (y - x)| ≤ W ∧ |J x y| ≤ B) :
    |averageResponse d2 J| ≤ (Fintype.card G : ℝ) * W * B / 4 := by
  have hc : 0 < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  have hs : |∑ x, ∑ y, d2 (y - x) * J x y| ≤ (Fintype.card G : ℝ) ^ 2 * (W * B) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ : G, ∑ _ : G, W * B := by
        apply Finset.sum_le_sum
        intro x _
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        exact Finset.sum_le_sum fun y _ => by
          rw [abs_mul]
          exact mul_le_mul (h x y).1 (h x y).2 (abs_nonneg _) hW
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  unfold averageResponse
  rw [abs_mul, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), abs_of_pos hc]
  calc
    _ ≤ (1 / 4) / (Fintype.card G : ℝ) * ((Fintype.card G : ℝ) ^ 2 * (W * B)) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by field_simp

end SigmaModel.DriftFiniteSide
