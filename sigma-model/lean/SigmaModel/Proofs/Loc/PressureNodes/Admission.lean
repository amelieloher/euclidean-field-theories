module

public import SigmaModel.Defs.Step.Prefix
public import SigmaModel.Proofs.Tools.Chain.Setup

/-! LocPressureNodes, admission of a rectangle at the chosen depth (L3185, L3207). -/

public section

namespace SigmaModel.LocPressureNodes

open Real

private theorem square_succ_le_pow {L : ℕ} (hL : 4 ≤ L) (d : ℕ) :
    ((d : ℝ) + 1) ^ 2 ≤ (L : ℝ) ^ d := by
  have hL' : (4 : ℝ) ≤ L := by exact_mod_cast hL
  induction d with
  | zero => norm_num
  | succ d ih =>
    rw [Nat.cast_succ, pow_succ]
    have h : ((d : ℝ) + 1 + 1) ^ 2 ≤ 4 * ((d : ℝ) + 1) ^ 2 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) d]
    exact h.trans ((mul_le_mul_of_nonneg_left ih (by norm_num)).trans
      (by simpa [pow_succ, mul_comm] using mul_le_mul_of_nonneg_right hL' (pow_nonneg
        (show 0 ≤ (L : ℝ) by positivity) d)))

/-- The largest required cutoff width, in units at the selected depth, is logarithmic squared. -/
theorem cutoff_width {n : ℕ} {s : StepScales n} (hn : 3 ≤ n)
    (hL : 4 ≤ s.L) (hH : 2 ≤ s.H) {i k : ℕ} (hi : i ≤ s.N) (hk : k ≤ i)
    {B b : ℝ} (hB : 4 ≤ B) (hl : 1 ≤ log B)
    (hγB : stiffGamma n s.L ≤ B) (hb : b ≤ 2 * B) (hr : s.InRange i b) :
    (s.M k : ℝ) ≤ 17 * log B ^ 2 * (s.L : ℝ) ^ (i - k) := by
  have hγ := Tools.stiffGamma_nonneg hn (by omega : 1 ≤ s.L)
  have hki : s.N - k = (s.N - i) + (i - k) := by omega
  have he : s.h k = s.h i + stiffGamma n s.L * (i - k : ℕ) := by
    unfold StepScales.h stepH
    rw [hki, Nat.cast_add]
    ring
  have hpos : 2 ≤ s.h k := by
    unfold StepScales.h stepH
    exact hH.trans (le_add_of_nonneg_right (by positivity))
  have hbp : 0 < B := by linarith
  have hd : 0 ≤ ((i - k : ℕ) : ℝ) := Nat.cast_nonneg _
  have hhi : s.h i ≤ 4 * B := by linarith only [hr.1, hb]
  have hu : s.h k ≤ 4 * B * (1 + (i - k : ℕ)) := by
    rw [he]
    nlinarith only [hhi, mul_le_mul_of_nonneg_right hγB hd,
      mul_nonneg hbp.le hd]
  have hlog := log_le_log (by linarith : 0 < s.h k) hu
  rw [log_mul (by positivity : 4 * B ≠ 0) (by positivity),
    log_mul (by norm_num : (4 : ℝ) ≠ 0) hbp.ne'] at hlog
  have hlogd := log_le_sub_one_of_pos (by positivity : 0 < 1 + ((i - k : ℕ) : ℝ))
  have hlog4 := log_le_log (by norm_num : 0 < (4 : ℝ)) hB
  have hlog_upper : log (s.h k) ≤ 4 * log B * (((i - k : ℕ) : ℝ) + 1) := by
    nlinarith only [hlog, hlogd, hlog4, hl, hd,
      mul_nonneg (show 0 ≤ log B - 1 by linarith) hd]
  have hlognn := log_nonneg (show 1 ≤ s.h k by linarith)
  have hsq := pow_le_pow_left₀ hlognn hlog_upper 2
  have hp := square_succ_le_pow hL (i - k)
  have hpow1 : 1 ≤ (s.L : ℝ) ^ (i - k) :=
    one_le_pow₀ (by exact_mod_cast (show 1 ≤ s.L by omega))
  have hlog1 : 1 ≤ log B ^ 2 := one_le_pow₀ hl
  have hce : (s.M k : ℝ) < log (s.h k) ^ 2 + 1 :=
    Nat.ceil_lt_add_one (sq_nonneg _)
  have hsq' : log (s.h k) ^ 2 ≤ 16 * log B ^ 2 * (s.L : ℝ) ^ (i - k) := by
    calc
      _ ≤ _ := hsq
      _ = 16 * log B ^ 2 * (((i - k : ℕ) : ℝ) + 1) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity)
  have hone : 1 ≤ log B ^ 2 * (s.L : ℝ) ^ (i - k) :=
    one_le_mul_of_one_le_of_one_le hlog1 hpow1
  linarith only [hce, hsq', hone]

end SigmaModel.LocPressureNodes
