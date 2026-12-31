module

public import Phi44.Defs.S12.Setup
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! The Fourier multiplier of the block sum at the momentum of the spin wave. -/

public section

namespace Phi44.Proofs.S12Step

private theorem abs_sin_natural_mul (n : ℕ) (x : ℝ) :
    |Real.sin (n * x)| ≤ n * |Real.sin x| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, Real.sin_add]
    calc
      _ ≤ |Real.sin (n * x) * Real.cos x| + |Real.cos (n * x) * Real.sin x| := abs_add_le _ _
      _ ≤ (n : ℝ) * |Real.sin x| * 1 + 1 * |Real.sin x| := by
        rw [abs_mul, abs_mul]
        exact add_le_add
          (mul_le_mul ih (Real.abs_cos_le_one x) (abs_nonneg _) (by positivity))
          (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _))
      _ = _ := by ring

/-- The factor beside the projected force in (I) has modulus at most one. -/
theorem blockSymbol_abs_le_one {N : ℕ} [NeZero N] (s : ℕ) (p : TorusSite N) :
    |blockSymbol s p| ≤ 1 := by
  have hw₀ : 0 ≤ omegaSymbol (torusMomentum p) := by
    exact Finset.sum_nonneg fun i _ =>
      mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.cos_le_one _))
  have hw₁ : omegaSymbol (torusMomentum p) ≤ 16 := by
    calc
      _ ≤ ∑ _ : Fin 4, (4 : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        change 2 * (1 - Real.cos (torusMomentum p i)) ≤ 4
        linarith only [Real.neg_one_le_cos (torusMomentum p i)]
      _ = _ := by norm_num
  have hb : |1 - omegaSymbol (torusMomentum p) / 64| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [blockSymbol, abs_mul, Finset.abs_prod]
  refine (mul_le_mul hb ?_ (Finset.prod_nonneg fun _ _ => abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  apply Finset.prod_le_one₀
  · intro i _
    exact abs_nonneg _
  · intro e _
    split_ifs with h
    · simp
    · rw [abs_div, abs_mul (s : ℝ), abs_of_nonneg (show (0 : ℝ) ≤ s from Nat.cast_nonneg s)]
      by_cases hs : s = 0
      · simp [hs]
      · apply (div_le_iff₀ (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs)) (abs_pos.mpr h))).2
        rw [one_mul, show (s : ℝ) * torusMomentum p e / 2 = s * (torusMomentum p e / 2) by ring]
        exact abs_sin_natural_mul s _

end Phi44.Proofs.S12Step
