module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Even tori with arbitrarily small regularizing mass

An even side can be taken past any prescribed bound while keeping
the mass times its square equal to one.
-/

open Set

namespace Phi44.Proofs

public theorem cubic_grid_with_small_mass (N₀ : ℕ) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ∃ N ≥ N₀, ∃ _ : NeZero N, Even N ∧ ∃ t ∈ Ioc (0 : ℝ) 1, t ≤ t₀ ∧ 1 ≤ t * (N : ℝ) ^ 2 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max (N₀ : ℝ) (max 1 t₀⁻¹))
  let N := 2 * n
  have hn₀ : (1 : ℝ) < n := ((le_max_left ..).trans (le_max_right ..)).trans_lt hn
  have hn' : 0 < n := by exact_mod_cast (show (0 : ℝ) < n by linarith only [hn₀])
  have hN : n ≤ N := by dsimp [N]; omega
  have hN₁ : 1 ≤ N := (Nat.succ_le_of_lt hn').trans hN
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN₁
  have hN₂ : (1 : ℝ) ≤ (N : ℝ) ^ 2 := one_le_pow₀ hNR
  have hN₂' : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hNR) (show (0 : ℝ) ≤ N by positivity)]
  have he : t₀⁻¹ ≤ (N : ℝ) ^ 2 := (((le_max_right ..).trans (le_max_right ..)).trans_lt hn).le.trans
    ((Nat.cast_le.mpr hN).trans hN₂')
  have hNp : 0 < (N : ℝ) ^ 2 := zero_lt_one.trans_le hN₂
  let t := ((N : ℝ) ^ 2)⁻¹
  have hNn₀ : N₀ ≤ n := (Nat.cast_le (α := ℝ)).mp ((le_max_left ..).trans_lt hn).le
  refine ⟨N, hNn₀.trans hN, ⟨(zero_lt_one.trans_le hN₁).ne'⟩, even_two_mul n, t,
    ⟨inv_pos.mpr hNp, inv_le_one_of_one_le₀ hN₂⟩, ?_, ?_⟩
  · have hh := inv_anti₀ (inv_pos.mpr ht₀) he
    simpa only [inv_inv] using hh
  · rw [inv_mul_cancel₀ hNp.ne']

end Phi44.Proofs
