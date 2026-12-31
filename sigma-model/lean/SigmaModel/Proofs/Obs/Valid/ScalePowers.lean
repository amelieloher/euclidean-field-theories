module

public import SigmaModel.Statements.Obs.Scales
public import SigmaModel.Proofs.Loc.Score.Scales
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Scalar size estimates in L1016–L1021, L1090–L1102 and L1306–L1311. -/

public section

open Real Filter

namespace SigmaModel.ObsValid

theorem window_bounds {t : ℝ} (ht : 1 ≤ t) :
    t ^ 2 ≤ (⌈t ^ 2⌉₊ : ℝ) ∧ (⌈t ^ 2⌉₊ : ℝ) ≤ 2 * t ^ 2 :=
  ⟨Nat.le_ceil _, by nlinarith [Nat.ceil_lt_add_one (sq_nonneg t)]⟩

theorem window_budget {t K : ℝ} {s : ℕ} (ht : 1 ≤ t) (hK : 0 ≤ K)
    (hlarge : K * 2 ^ s ≤ t) :
    K * (⌈t ^ 2⌉₊ : ℝ) ^ s ≤ t ^ (2 * (s : ℝ) + 1) := by
  have ht0 : 0 < t := by linarith
  calc
    _ ≤ K * (2 * t ^ 2) ^ s := by gcongr; exact (window_bounds ht).2
    _ = (K * 2 ^ s) * t ^ (2 * s) := by rw [mul_pow, pow_mul]; ring
    _ ≤ t * t ^ (2 * s) := mul_le_mul_of_nonneg_right hlarge (by positivity)
    _ = _ := by
      rw [Real.rpow_add ht0, Real.rpow_one,
        show (2 : ℝ) * s = ((2 * s : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast]
      ring

theorem combined_budget {t K P : ℝ} {s : ℕ} (ht : 1 ≤ t) (hK : 0 ≤ K)
    (hlarge : K * 2 ^ s ≤ t) :
    K * (⌈t ^ 2⌉₊ : ℝ) ^ s * (t ^ P) ^ s ≤ t ^ (2 * (s : ℝ) + 1 + P * s) := by
  have ht0 : 0 < t := by linarith
  calc
    _ ≤ t ^ (2 * (s : ℝ) + 1) * (t ^ P) ^ s :=
      mul_le_mul_of_nonneg_right (window_budget ht hK hlarge) (by positivity)
    _ = _ := by rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le, ← Real.rpow_add ht0]

theorem small_error_delta {h P D K : ℝ} {s : ℕ}
    (hh : 0 < h) (ht : 1 ≤ log h) (hK : 0 ≤ K) (hc : K * 2 ^ s ≤ log h)
    (hD : 2 * (s : ℝ) + 1 + P * s ≤ D)
    (hs : log h ^ (2 * (s : ℝ) + 1 + P * s + P) ≤ h ^ (1 / 2 : ℝ))
    (hd : log h ^ (2 * (s : ℝ) + 1 + P * s + D) ≤ h) :
    K * (⌈log h ^ 2⌉₊ : ℝ) ^ s * (log h ^ P) ^ s * (log h ^ P / √h) ≤ 1 ∧
    K * (⌈log h ^ 2⌉₊ : ℝ) ^ s * (log h ^ P) ^ s * (h ^ 3)⁻¹ ≤
      log h ^ D / h ^ 3 ∧
    K * (⌈log h ^ 2⌉₊ : ℝ) ^ s * (log h ^ P) ^ s *
      (log h ^ D / h ^ 3) * h ^ 2 ≤ 1 := by
  have ht0 : 0 < log h := by linarith
  have hb := combined_budget (P := P) ht hK hc
  have hsqrt : 0 < √h := Real.sqrt_pos.2 hh
  refine ⟨?_, ?_, ?_⟩
  · rw [← Real.sqrt_eq_rpow] at hs
    rw [← mul_div_assoc, div_le_iff₀ hsqrt, one_mul]
    exact (mul_le_mul_of_nonneg_right hb (by positivity)).trans
      (by rwa [← Real.rpow_add ht0])
  · rw [← div_eq_mul_inv, div_le_div_iff_of_pos_right (by positivity)]
    exact hb.trans (Real.rpow_le_rpow_of_exponent_le ht hD)
  · have hbound := mul_le_mul_of_nonneg_right hb (show 0 ≤ log h ^ D by positivity)
    rw [← Real.rpow_add ht0] at hbound
    calc
      _ = (K * (⌈log h ^ 2⌉₊ : ℝ) ^ s * (log h ^ P) ^ s * log h ^ D) / h := by
        field_simp
      _ ≤ 1 := (div_le_one hh).2 (hbound.trans hd)


end SigmaModel.ObsValid
