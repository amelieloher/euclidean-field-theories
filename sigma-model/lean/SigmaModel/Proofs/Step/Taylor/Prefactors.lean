module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! Terms from the changed strength in ModelTaylor (L2082–L2084). -/

public section

namespace SigmaModel.ModelTaylorAux

/-- Uniform bounds for the three changed prefactors in L2083. -/
theorem prefactor_bounds {b α ζ K : ℝ} (hb : 1 ≤ b) (hK : 0 ≤ K)
    (hα : |α| ≤ K) (hζ : |ζ| ≤ K) (hlarge : 4 * K ≤ b) :
    let Δ := α + ζ / b
    let B := b + Δ
    0 < B ∧ |ζ / b| ≤ K / b ∧ |Δ| ≤ 2 * K ∧
      |B⁻¹ - b⁻¹| ≤ 4 * K / b ^ 2 := by
  dsimp only
  have hb' : 0 < b := zero_lt_one.trans_le hb
  have hz : |ζ / b| ≤ K / b := by
    rw [abs_div, abs_of_pos hb']
    exact div_le_div_of_nonneg_right hζ hb'.le
  have hzK : |ζ / b| ≤ K := hz.trans (div_le_self hK hb)
  have hΔ : |α + ζ / b| ≤ 2 * K := (abs_add_le _ _).trans (by linarith)
  let B := b + (α + ζ / b)
  have hB : b / 2 ≤ B := by
    have hh := (abs_le.mp hΔ).1
    dsimp [B]
    linarith
  have hB' : 0 < B := (by positivity : 0 < b / 2).trans_le hB
  refine ⟨hB', hz, hΔ, ?_⟩
  change |B⁻¹ - b⁻¹| ≤ _
  rw [inv_sub_inv hB'.ne' hb'.ne',
    show b - B = -(α + ζ / b) by dsimp [B]; ring]
  rw [abs_div, abs_neg, abs_of_pos (mul_pos hB' hb')]
  apply (div_le_div_iff₀ (mul_pos hB' hb') (sq_pos_of_pos hb')).mpr
  calc
    _ ≤ (2 * K) * b ^ 2 := mul_le_mul_of_nonneg_right hΔ (sq_nonneg _)
    _ = (4 * K) * (b / 2 * b) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hB hb'.le) (by positivity)

/-- The precise polynomial terms omitted when the prefactors of L2083 are restored. -/
theorem poly_prefactor_identity (b α ζ Q₁₁ Q₁₂ Q₂₁ Q₂₂ Q₂₃ : ℝ) :
    let Δ := α + ζ / b
    let B := b + Δ
    (Q₁₁ + B * Q₁₂ + B⁻¹ * Q₂₁ + Q₂₂ + B * Q₂₃) -
      (Q₁₁ + (b + α) * Q₁₂ + b⁻¹ * Q₂₁ + Q₂₂ + b * Q₂₃) =
      ζ / b * Q₁₂ + (B⁻¹ - b⁻¹) * Q₂₁ + Δ * Q₂₃ := by
  dsimp only
  ring

end SigmaModel.ModelTaylorAux
