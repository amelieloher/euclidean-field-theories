module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.Exponential

/-! Absorption of the long-load polynomial and the output load weight, L1879–L1883. -/

public section

namespace SigmaModel.Contraction

/-- The long-load budget absorbs four inverse powers of the block side. -/
theorem long_weight (s C D : ℝ) (m : ℕ) (hs : 0 ≤ s) (hD : 0 < D) :
    ∃ A : ℝ, 0 < A ∧ ∀ (ℓ h t : ℝ), 1 ≤ ℓ → s * C ≤ ℓ →
      1 ≤ h → ℓ ^ (1 / 4 : ℝ) < h → t ≤ C * (1 + h / ℓ) →
      Real.exp (s * t) * (D * (1 + h) ^ m) ≤ A / ℓ ^ 4 * Real.exp (32 * h) := by
  let A := Real.exp (s * C) * D * 2 ^ m * ((m + 16).factorial : ℝ)
  refine ⟨A, by dsimp [A]; positivity, ?_⟩
  intro ℓ h t hℓ hsℓ hh hshort ht
  have hℓ₀ : 0 < ℓ := by linarith
  have hh₀ : 0 < h := by linarith
  have hs' : s * C * (h / ℓ) ≤ h := by
    rw [← mul_div_assoc, div_le_iff₀ hℓ₀]
    simpa only [mul_comm h ℓ] using mul_le_mul_of_nonneg_right hsℓ hh₀.le
  have he : s * t ≤ s * C + h := by
    have ht' := mul_le_mul_of_nonneg_left ht hs
    linarith [show s * (C * (1 + h / ℓ)) = s * C + s * C * (h / ℓ) by ring]
  have hpow : ℓ ≤ h ^ 4 := by
    have hp := pow_le_pow_left₀ (Real.rpow_nonneg hℓ₀.le _) hshort.le 4
    rw [← Real.rpow_mul_natCast hℓ₀.le] at hp
    norm_num at hp
    exact hp
  have hℓ4 : ℓ ^ 4 ≤ h ^ 16 := by
    calc
      _ ≤ (h ^ 4) ^ 4 := pow_le_pow_left₀ hℓ₀.le hpow _
      _ = _ := by ring
  have hpoly : (1 + h) ^ m ≤ 2 ^ m * h ^ m := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) m
  have hexp : h ^ (m + 16) ≤ ((m + 16).factorial : ℝ) * Real.exp h := by
    have h := Real.pow_div_factorial_le_exp h hh₀.le (m + 16)
    have hp : (0 : ℝ) < (m + 16).factorial := by positivity
    simpa only [mul_comm (Real.exp _)] using (div_le_iff₀ hp).mp h
  rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hℓ₀ 4)]
  calc
    _ ≤ Real.exp (s * C + h) * (D * (2 ^ m * h ^ m)) * h ^ 16 := by
      gcongr
    _ = (Real.exp (s * C) * D * 2 ^ m) * (h ^ (m + 16) * Real.exp h) := by
      rw [Real.exp_add, pow_add]
      ring
    _ ≤ (Real.exp (s * C) * D * 2 ^ m) *
        (((m + 16).factorial : ℝ) * Real.exp h * Real.exp h) := by gcongr
    _ = A * Real.exp (h + h) := by rw [Real.exp_add]; dsimp [A]; ring
    _ ≤ A * Real.exp (32 * h) := by
      gcongr
      linarith

end SigmaModel.Contraction
