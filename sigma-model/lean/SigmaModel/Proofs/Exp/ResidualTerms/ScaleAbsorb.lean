module

public import SigmaModel.Statements.Exp.Scales

/-!
# Absorbing the residual tail in the requested power of g (L1623–L1629)

The number of polynomial factors is fixed before the block scale. The window
decay beats every fixed power of the strength, even after the site count.
-/

public section

namespace SigmaModel.ResidualWalks

theorem tail_absorb (X : StepData) (s A m : ℕ) (K C D : ℝ)
    (hs₁ : m ≤ s) (hs₂ : A + 1 ≤ s) (hK : 1 ≤ K)
    (_hC : 0 ≤ C) (hCK : C ≤ K) (hD : 0 < D) (hDK : D ≤ K)
    (hX : X.IsLarge s K) :
    C * X.big ^ m * X.b * Real.exp (-(X.M : ℝ) / D) ≤ X.eps ^ A := by
  have hbig := hX.normal.big
  have hb := hX.normal.strength
  have hb₀ : 0 < X.b := zero_lt_one.trans_le hb
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  have hex : Real.exp (-(X.M : ℝ) / D) ≤ Real.exp (-(X.M : ℝ) / K) := by
    apply Real.exp_le_exp.mpr
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hD hDK
  have hprod : C * X.big ^ m * X.b * Real.exp (-(X.M : ℝ) / D) * X.b ^ A ≤ 1 := by
    calc
      _ = C * X.big ^ m * X.b ^ (A + 1) * Real.exp (-(X.M : ℝ) / D) := by
        rw [pow_succ]
        ring
      _ ≤ K * X.big ^ s * X.b ^ s * Real.exp (-(X.M : ℝ) / K) := by
        gcongr
      _ ≤ 1 := hX.tail
  have h₁ : C * X.big ^ m * X.b * Real.exp (-(X.M : ℝ) / D) ≤ (X.b ^ A)⁻¹ := by
    rw [← one_div]
    exact (le_div_iff₀ (pow_pos hb₀ _)).mpr hprod
  have hsqrt : √X.b ≤ X.b := by
    rw [Real.sqrt_le_iff]
    exact ⟨hb₀.le, le_self_pow₀ hb (by norm_num)⟩
  have hi : X.b⁻¹ ≤ X.eps := by
    unfold StepData.eps
    exact inv_anti₀ (Real.sqrt_pos.2 hb₀) hsqrt
  exact h₁.trans (by rw [← inv_pow]; exact pow_le_pow_left₀ (inv_nonneg.mpr hb₀.le) hi A)

theorem small_polynomial_u (X : StepData) (s m : ℕ) (K C : ℝ)
    (hm : m + 1 ≤ s) (hK : 1 ≤ K) (hC : 0 ≤ C) (hCK : 2 * C ≤ K)
    (hX : X.IsLarge s K) :
    C * X.big ^ m * X.u ≤ 1 := by
  have hbig := hX.normal.big
  have hp : X.p ≤ X.big := by
    unfold StepData.big
    linarith [Nat.cast_nonneg (α := ℝ) X.M]
  have he : 0 ≤ X.eps := by unfold StepData.eps; positivity
  calc
    _ ≤ C * X.big ^ m * (2 * (X.eps * X.p)) :=
      mul_le_mul_of_nonneg_left hX.window.2 (by positivity)
    _ = (2 * C) * X.big ^ m * X.p * X.eps := by ring
    _ ≤ K * X.big ^ (m + 1) * X.eps := by
      rw [pow_succ]
      apply mul_le_mul_of_nonneg_right _ he
      calc
        _ ≤ K * X.big ^ m * X.p :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCK
            (pow_nonneg (zero_le_one.trans hbig) _)) (zero_le_one.trans hX.one_le_p)
        _ = K * (X.big ^ m * X.p) := by ring
        _ ≤ K * (X.big ^ m * X.big) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp
            (pow_nonneg (zero_le_one.trans hbig) _)) (zero_le_one.trans hK)
    _ ≤ K * X.big ^ s * X.eps := by
      gcongr
    _ ≤ 1 := hX.small

end SigmaModel.ResidualWalks
