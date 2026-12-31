module

public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Integer cutoff radii

At sufficiently fine spacing the integer radii approximate the
chosen real cutoffs and preserve the separation of the thin tail.
-/

namespace Phi44.Proofs

public theorem cubic_grid_cutoff_indices {R κ ρ : ℝ} (hR : 0 < R) (hκ : 0 < κ) (hρ : 0 < ρ)
    (hsmall : 4 * ρ < κ / 2) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ [NeZero N],
      ∃ L A S : ℕ, 0 < L ∧ 2 * (S + 1) < A ∧
        (L : ℝ) ≤ R * N / (8 * Real.pi) ∧ R / (16 * Real.pi) ≤ (L : ℝ) / N ∧
        (κ / 2) ≤ (A : ℝ) / N ∧ (A : ℝ) / N ≤ κ ∧
        2 * ρ * N / (2 * Real.pi) ≤ S ∧ ((S : ℝ) + 1) / N ≤ 2 * ρ := by
  let l := R / (16 * Real.pi)
  have hl : 0 < l := by dsimp [l]; positivity
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max (1 / l) (max (2 / κ) (2 / ρ)))
  refine ⟨N₀, fun N hN _ => ?_⟩
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos _)
  have hN' := hN₀.trans_le (Nat.cast_le.mpr hN)
  have h₁ : 1 < l * (N : ℝ) := by
    have := (div_lt_iff₀ hl).mp ((le_max_left ..).trans_lt hN')
    linarith only [this]
  have h₂ : 2 < κ * (N : ℝ) := by
    have := (div_lt_iff₀ hκ).mp (((le_max_left ..).trans (le_max_right ..)).trans_lt hN')
    linarith only [this]
  have h₃ : 2 < ρ * (N : ℝ) := by
    have := (div_lt_iff₀ hρ).mp (((le_max_right ..).trans (le_max_right ..)).trans_lt hN')
    linarith only [this]
  let L : ℕ := ⌊2 * l * N⌋₊
  let A : ℕ := ⌊κ * N⌋₊
  let S : ℕ := ⌈ρ * N⌉₊
  have hL₁ : l ≤ (L : ℝ) / N := by
    apply (le_div_iff₀ hn).mpr
    have h := Nat.lt_floor_add_one (2 * l * N)
    change 2 * l * (N : ℝ) < (L : ℝ) + 1 at h
    linarith only [h, h₁]
  have hA₁ : κ / 2 ≤ (A : ℝ) / N := by
    apply (le_div_iff₀ hn).mpr
    have h := Nat.lt_floor_add_one (κ * N)
    change κ * (N : ℝ) < (A : ℝ) + 1 at h
    linarith only [h, h₂]
  have hS₁ : ((S : ℝ) + 1) / N ≤ 2 * ρ := by
    apply (div_le_iff₀ hn).mpr
    have h := Nat.ceil_lt_add_one (show 0 ≤ ρ * (N : ℝ) by positivity)
    change (S : ℝ) < ρ * (N : ℝ) + 1 at h
    linarith only [h, h₃]
  have hSep : 2 * (S + 1) < A := by
    have h := mul_lt_mul_of_pos_right (show 2 * (((S : ℝ) + 1) / N) < (A : ℝ) / N from
      (mul_le_mul_of_nonneg_left hS₁ (by norm_num)).trans_lt
        ((show 2 * (2 * ρ) < κ / 2 by linarith only [hsmall]).trans_le hA₁)) hn
    rw [mul_assoc, div_mul_cancel₀ _ hn.ne', div_mul_cancel₀ _ hn.ne'] at h
    exact_mod_cast h
  have hLm : (L : ℝ) ≤ R * N / (8 * Real.pi) := by
    refine (Nat.floor_le (show 0 ≤ 2 * l * (N : ℝ) by positivity)).trans_eq ?_
    dsimp [l]
    ring
  have hSm : 2 * ρ * N / (2 * Real.pi) ≤ S := by
    have hp : (1 : ℝ) ≤ Real.pi := by linarith only [Real.pi_gt_three]
    have he : 2 * ρ * (N : ℝ) / (2 * Real.pi) = (ρ * N) / Real.pi := by ring
    rw [he]
    exact (div_le_self (by positivity) hp).trans (Nat.le_ceil _)
  refine ⟨L, A, S, Nat.cast_pos.mp ((div_pos_iff_of_pos_right hn).mp (hl.trans_le hL₁)),
    hSep, hLm, hL₁, hA₁, (div_le_iff₀ hn).mpr (Nat.floor_le (by positivity)), hSm, hS₁⟩

end Phi44.Proofs
