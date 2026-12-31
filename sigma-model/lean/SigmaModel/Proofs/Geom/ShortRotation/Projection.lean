module

public import SigmaModel.Statements.Geom.ShortRotation
public import Mathlib.Tactic.Module

/-! Variation of the tangential projection in P2:L5644. -/

public section

namespace SigmaModel.ShortRotation

/-- The projection formula is Lipschitz in its pole on the closed unit ball. -/
theorem projection_difference {n : ℕ} (u v z : Amb n)
    (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    ‖Bg.spinProj v z - Bg.spinProj u z‖ ≤ 2 * ‖u - v‖ * ‖z‖ := by
  have he : Bg.spinProj v z - Bg.spinProj u z =
      inner ℝ u z • (u - v) + inner ℝ (u - v) z • v := by
    simp only [Bg.spinProj, inner_sub_left, sub_smul, smul_sub]
    abel
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have h₁ := mul_le_mul_of_nonneg_right (abs_real_inner_le_norm u z)
    (norm_nonneg (u - v))
  have h₂ := mul_le_mul_of_nonneg_right (abs_real_inner_le_norm (u - v) z)
    (norm_nonneg v)
  calc
    _ ≤ (‖u‖ * ‖z‖) * ‖u - v‖ + (‖u - v‖ * ‖z‖) * ‖v‖ := add_le_add h₁ h₂
    _ ≤ (1 * ‖z‖) * ‖u - v‖ + (‖u - v‖ * ‖z‖) * 1 := by gcongr
    _ = _ := by ring

end SigmaModel.ShortRotation
