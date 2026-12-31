module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The sum over matched stops, paper line 2387. -/

namespace Phi44.Proofs

private noncomputable def tangentWeight (b g : ℝ) (j : ℕ) : ℝ :=
  ((b ^ j) ^ 2)⁻¹ * (1 + g * j) ^ (1 / 3 : ℝ)

private theorem tangent_weight_ratio {b g : ℝ} (hb : 3 ≤ b) (hg : 0 ≤ g) (hg' : g ≤ 1)
    (j : ℕ) :
    tangentWeight b g (j + 1) ≤ tangentWeight b g j / 2 := by
  have hb₀ : 0 < b := by linarith
  have hx : 0 < 1 + g * j := by positivity
  have hy : 1 + g * (j + 1 : ℕ) ≤ 2 * (1 + g * j) := by
    push_cast
    nlinarith only [hg', mul_nonneg hg (Nat.cast_nonneg j)]
  have he : (2 : ℝ) ^ (1 / 3 : ℝ) ≤ 2 := by
    calc
      _ ≤ (2 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = _ := Real.rpow_one _
  have hr : (1 + g * (j + 1 : ℕ)) ^ (1 / 3 : ℝ) ≤
      2 * (1 + g * j) ^ (1 / 3 : ℝ) := calc
    _ ≤ (2 * (1 + g * j)) ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hy (by norm_num)
    _ = _ := Real.mul_rpow (by norm_num) hx.le
    _ ≤ _ := mul_le_mul_of_nonneg_right he (Real.rpow_nonneg hx.le _)
  have hbs : 4 ≤ b ^ 2 := by nlinarith only [hb, sq_nonneg (b - 3)]
  unfold tangentWeight
  rw [pow_succ b j, mul_pow, mul_inv]
  calc
    _ ≤ ((b ^ j) ^ 2)⁻¹ * (b ^ 2)⁻¹ * (2 * (1 + g * j) ^ (1 / 3 : ℝ)) :=
      mul_le_mul_of_nonneg_left hr (by positivity)
    _ = ((b ^ 2)⁻¹ * 2) * (((b ^ j) ^ 2)⁻¹ * (1 + g * j) ^ (1 / 3 : ℝ)) := by ring
    _ ≤ (1 / 2) * (((b ^ j) ^ 2)⁻¹ * (1 + g * j) ^ (1 / 3 : ℝ)) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [inv_mul_eq_div, div_le_iff₀ (sq_pos_of_pos hb₀)]
      linarith only [hbs]
    _ = _ := by ring

/-- If each change within a level and each change between matched endpoints
has the scale from line 2387, the whole chain has that same scale. -/
public theorem tangent_chain {b g D E : ℝ} (hb : 3 ≤ b) (hg : 0 ≤ g) (hg' : g ≤ 1)
    (hD : 0 ≤ D) (hE : 0 ≤ E) {M : ℕ} (p q : ℕ → ℝ)
    (hwithin : ∀ j ≤ M, |p j - q j| ≤ D * ((b ^ j) ^ 2)⁻¹ * (1 + g * j) ^ (1 / 3 : ℝ))
    (hmatch : ∀ j < M, |q j - p (j + 1)| ≤ E * ((b ^ j) ^ 2)⁻¹ * (1 + g * j) ^ (1 / 3 : ℝ)) :
    ∀ j ≤ M, |p j - p M| ≤ 2 * (D + E) * ((b ^ j) ^ 2)⁻¹ * (1 + g * j) ^ (1 / 3 : ℝ) := by
  simp only [mul_assoc] at hwithin hmatch ⊢
  change ∀ j ≤ M, |p j - p M| ≤ 2 * ((D + E) * tangentWeight b g j)
  intro j hj
  refine Nat.decreasingInduction (motive := fun j _ =>
    |p j - p M| ≤ 2 * ((D + E) * tangentWeight b g j)) ?_ ?_ hj
  · intro j hj ih
    have hstep : |p j - p (j + 1)| ≤ (D + E) * tangentWeight b g j := calc
      _ ≤ |p j - q j| + |q j - p (j + 1)| := abs_sub_le _ _ _
      _ ≤ D * tangentWeight b g j + E * tangentWeight b g j :=
        add_le_add (hwithin j hj.le) (hmatch j hj)
      _ = _ := (add_mul ..).symm
    have hr := mul_le_mul_of_nonneg_left (tangent_weight_ratio hb hg hg' j)
      (add_nonneg hD hE)
    calc
      _ ≤ |p j - p (j + 1)| + |p (j + 1) - p M| := abs_sub_le _ _ _
      _ ≤ _ := by linarith only [hstep, ih, hr]

  · rw [sub_self, abs_zero]
    unfold tangentWeight
    positivity

end Phi44.Proofs
