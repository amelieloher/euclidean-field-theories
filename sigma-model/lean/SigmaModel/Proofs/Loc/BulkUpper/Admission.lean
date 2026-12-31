module

public import SigmaModel.Proofs.Tools.Chain.Setup
import Mathlib.Tactic.Linarith

/-! Admission of the auxiliary square for `LocBulkUpper` (L3185). -/

public section

namespace SigmaModel.LocBulkUpper

/-- The cutoff widths at earlier levels grow at most as the side of the tower. -/
theorem cutoff_width {n : ℕ} {s : StepScales n} (hn : 3 ≤ n) (hL : 2 ≤ s.L)
    (hH : 2 ≤ s.H) {i k : ℕ} (hi : i ≤ s.N) (hk : k ≤ i)
    {b : ℝ} (hb : 2 ≤ b) (hl : 1 ≤ Real.log b) (hγb : stiffGamma n s.L ≤ b)
    (hr : s.InRange i b) :
    (s.M k : ℝ) ≤ 17 * Real.log b ^ 2 * (s.L : ℝ) ^ (i - k) := by
  have hγ := Tools.stiffGamma_nonneg hn (by omega : 1 ≤ s.L)
  let d := i - k
  have hd : s.N - k = (s.N - i) + d := by omega
  have he : s.h k = s.h i + stiffGamma n s.L * d := by
    simp only [StepScales.h, stepH, hd, Nat.cast_add]
    ring
  have hpos : 0 < s.h k := by
    unfold StepScales.h stepH
    linarith [mul_nonneg hγ (show 0 ≤ ((s.N - k : ℕ) : ℝ) by positivity)]
  have hbound : s.h k ≤ 2 * b * (1 + (d : ℝ)) := by
    rw [he]
    nlinarith [hr.1, mul_le_mul_of_nonneg_right hγb (show 0 ≤ (d : ℝ) by positivity)]
  have hlog := Real.log_le_log hpos hbound
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by norm_num) (by positivity)] at hlog
  have hlog2 := Real.log_le_log (by norm_num : 0 < (2 : ℝ)) hb
  have hsqrt : 0 < Real.sqrt (1 + (d : ℝ)) := by positivity
  have hlogs := Real.log_le_sub_one_of_pos hsqrt
  rw [Real.log_sqrt (by positivity)] at hlogs
  have hnonneg : 0 ≤ Real.log (s.h k) := by
    apply Real.log_nonneg
    unfold StepScales.h stepH
    linarith [mul_nonneg hγ (show 0 ≤ ((s.N - k : ℕ) : ℝ) by positivity)]
  have hs : Real.log (s.h k) ≤ 2 * Real.log b + 2 * Real.sqrt (1 + (d : ℝ)) := by
    linarith
  have hsq := pow_le_pow_left₀ hnonneg hs 2
  have hpow : 1 + (d : ℝ) ≤ (s.L : ℝ) ^ d := by
    have hL' : (2 : ℝ) ≤ s.L := by exact_mod_cast hL
    induction d with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, Nat.cast_succ]
      nlinarith [mul_le_mul_of_nonneg_right hL' (pow_nonneg (by positivity : 0 ≤ (s.L : ℝ)) j),
        show 0 ≤ (j : ℝ) by positivity]
  have hlogpow : 1 ≤ Real.log b ^ 2 := one_le_pow₀ hl
  have hpow1 : 1 ≤ (s.L : ℝ) ^ d := by linarith [show 0 ≤ (d : ℝ) by positivity]
  have hce : (s.M k : ℝ) < Real.log (s.h k) ^ 2 + 1 :=
    Nat.ceil_lt_add_one (sq_nonneg _)
  change (s.M k : ℝ) ≤ 17 * Real.log b ^ 2 * (s.L : ℝ) ^ d
  nlinarith [Real.sq_sqrt (show 0 ≤ 1 + (d : ℝ) by positivity),
    sq_nonneg (Real.log b - Real.sqrt (1 + (d : ℝ))),
    mul_le_mul_of_nonneg_left hpow1 (sq_nonneg (Real.log b)),
    mul_le_mul_of_nonneg_right hlogpow (show 0 ≤ (s.L : ℝ) ^ d by positivity)]

end SigmaModel.LocBulkUpper
