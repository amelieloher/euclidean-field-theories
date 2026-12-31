module

public import SigmaModel.Proofs.Screen.HoleLabel.Scales
public import SigmaModel.Defs.Screen.Profiles
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
Scale arithmetic for the grid score at L6098–L6113: the logarithmic gain at
the retained top radius and the strip error both give the claimed denominator.
-/

public section

namespace SigmaModel.ScreenGridScore

open ScreenHoleLabelEnergy

theorem log_ratio {L J p : ℕ} (hL : 2 ≤ L) (hJ : J ≤ p) :
    1 + Real.log ((L : ℝ) ^ p / (L ^ J : ℕ)) =
      1 + ((p - J : ℕ) : ℝ) * Real.log L := by
  have hL' : (0 : ℝ) < L := by positivity
  rw [Nat.cast_pow, Real.log_div (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Nat.cast_sub hJ]
  ring

theorem top_log_compare {L J k : ℕ} (hL : 2 ≤ L) :
    let p := J + k / 2
    let d := 1 + Real.log ((L : ℝ) ^ (J + k) / (L ^ J : ℕ))
    let b := 1 + Real.log ((L : ℝ) ^ p / (L ^ J : ℕ))
    1 ≤ b ∧ 1 ≤ d ∧ d ≤ (2 + Real.log L) * b := by
  intro p d b
  have hlog : 0 ≤ Real.log (L : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ L))
  have hb : b = 1 + ((k / 2 : ℕ) : ℝ) * Real.log L := by
    dsimp [b, p]
    rw [log_ratio hL (by omega), Nat.add_sub_cancel_left]
  have hd : d = 1 + (k : ℝ) * Real.log L := by
    dsimp [d]
    rw [log_ratio hL (by omega), Nat.add_sub_cancel_left]
  rw [hb, hd]
  have hk : (k : ℝ) ≤ 2 * ((k / 2 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (by omega : k ≤ 2 * (k / 2) + 1)
  refine ⟨by linarith [mul_nonneg (Nat.cast_nonneg (k / 2)) hlog],
    by linarith [mul_nonneg (Nat.cast_nonneg k) hlog], ?_⟩
  nlinarith only [mul_le_mul_of_nonneg_right hk hlog,
    mul_nonneg (Nat.cast_nonneg (k / 2)) (sq_nonneg (Real.log (L : ℝ)))]

theorem strip_log_compare {L J k : ℕ} (hL : 2 ≤ L) :
    let S := (L : ℝ) ^ (J + k)
    let h := (L : ℝ) ^ (J + k / 2)
    let d := 1 + Real.log (S / (L ^ J : ℕ))
    h * d ≤ 2 * S := by
  intro S h d
  let m := k - k / 2
  have hm : k ≤ 2 * m := by dsimp [m]; omega
  have hlog : 0 ≤ Real.log (L : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ L))
  have hd : d = 1 + (k : ℝ) * Real.log L := by
    dsimp [d, S]
    rw [log_ratio hL (by omega), Nat.add_sub_cancel_left]
  have hpow : (m : ℝ) * Real.log L ≤ (L : ℝ) ^ m - 1 := by
    rw [← Real.log_pow]
    exact Real.log_le_sub_one_of_pos (by positivity)
  have hk := mul_le_mul_of_nonneg_right (show (k : ℝ) ≤ 2 * (m : ℝ) by exact_mod_cast hm) hlog
  have hdc : d ≤ 2 * (L : ℝ) ^ m := by rw [hd]; linarith
  have hSh : S = h * (L : ℝ) ^ m := by
    dsimp [S, h]
    rw [← pow_add]
    congr 1
    dsimp [m]
    omega
  rw [hSh]
  calc
    h * d ≤ h * (2 * (L : ℝ) ^ m) := mul_le_mul_of_nonneg_left hdc (by dsimp [h]; positivity)
    _ = _ := by ring

theorem beta_le_top {n L J p : ℕ} (hL : 2 ≤ L) (hJp : J ≤ p)
    {K β : ℝ} {B : ℕ → ℝ} (hK : 0 ≤ K) (hd : IsScreenScaleData n L J K β B) :
    β ≤ K * (L : ℝ) ^ p := by
  have hlog := log_one_le hL (J := J) (j := J) le_rfl
  rw [log_scale hL J J le_rfl] at hlog
  simp only [Nat.sub_self, Nat.cast_zero, zero_mul, add_zero, mul_one] at hlog
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  exact hd.2.1.trans (mul_le_mul_of_nonneg_left
    (hlog.trans (pow_le_pow_right₀ hL' hJp)) hK)

end SigmaModel.ScreenGridScore
