module

public import SigmaModel.Statements.Loc.PinnedPressure
public import SigmaModel.Proofs.Tools.Chain.Setup
public import SigmaModel.Proofs.Tools.Chain.Scales

/-! Choice and admission of the pin squares for the bulk pressure bound, L3185. -/

public section

namespace SigmaModel.LocBulkLower

open Real Filter

private theorem square_lag (d : ℕ) : ((d : ℝ) + 1)^2 ≤ 4 * (2 : ℝ)^d := by
  induction d with
  | zero => norm_num
  | succ d ih =>
    rw [Nat.cast_succ, pow_succ (2 : ℝ)]
    by_cases hd : 2 ≤ d
    · have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
      have h : ((d : ℝ) + 1 + 1)^2 ≤ 2 * ((d : ℝ) + 1)^2 := by
        nlinarith only [hd', sq_nonneg ((d : ℝ) - 2)]
      linarith only [h, ih]
    · interval_cases d <;> norm_num

/-- The cutoff widths measured at level i grow at most logarithmically squared in b. -/
theorem cutoff_bound {n : ℕ} {s : StepScales n} {i k : ℕ} {b : ℝ}
    (hn : 3 ≤ n) (hL : 2 ≤ s.L) (hH : 2 ≤ s.H) (hi : i ≤ s.N) (hk : k ≤ i)
    (hb : 2 ≤ b) (hl : 1 ≤ log b) (hγb : stiffGamma n s.L ≤ b)
    (hr : s.InRange i b) :
    (s.M k : ℝ) ≤ 37 * log b ^ 2 * (s.L : ℝ) ^ (i - k) := by
  have hγ := Tools.stiffGamma_nonneg hn (by omega : 1 ≤ s.L)
  have hki : s.N - k = (s.N - i) + (i - k) := by omega
  have he : s.h k = s.h i + stiffGamma n s.L * (i - k : ℕ) := by
    unfold StepScales.h stepH
    rw [hki, Nat.cast_add]
    ring
  have hh : 2 ≤ s.h k := by
    unfold StepScales.h stepH
    exact hH.trans (le_add_of_nonneg_right (by positivity))
  have hd : 0 ≤ ((i - k : ℕ) : ℝ) := by positivity
  have hu : s.h k ≤ 2 * b * (1 + (i - k : ℕ)) := by
    rw [he]
    nlinarith only [hr.1, mul_le_mul_of_nonneg_right hγb hd, mul_nonneg (show 0 ≤ b by linarith) hd]
  have hlog := log_le_log (by linarith : 0 < s.h k) hu
  rw [log_mul (by positivity : 2 * b ≠ 0) (by positivity),
    log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity : b ≠ 0)] at hlog
  have hlogd := log_le_sub_one_of_pos (by positivity : 0 < 1 + ((i - k : ℕ) : ℝ))
  have hlog2 := log_le_log (by norm_num : 0 < (2 : ℝ)) hb
  have hlog_upper : log (s.h k) ≤ 3 * log b * (((i - k : ℕ) : ℝ) + 1) := by
    nlinarith only [hlog, hlogd, hlog2, hl, hd,
      mul_nonneg (show 0 ≤ log b - 1 by linarith) hd]
  have hsq := pow_le_pow_left₀ (log_nonneg (by linarith : 1 ≤ s.h k)) hlog_upper 2
  have hpow : (2 : ℝ) ^ (i - k) ≤ (s.L : ℝ) ^ (i - k) :=
    pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hL) _
  have hs := (square_lag (i - k)).trans (mul_le_mul_of_nonneg_left hpow (by norm_num))
  have hce : (s.M k : ℝ) < log (s.h k) ^ 2 + 1 := Nat.ceil_lt_add_one (sq_nonneg _)
  have hsq' : log (s.h k) ^ 2 ≤ 36 * log b ^ 2 * (s.L : ℝ) ^ (i - k) := by
    calc
      _ ≤ _ := hsq
      _ = 9 * log b ^ 2 * (((i - k : ℕ) : ℝ) + 1)^2 := by ring
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hs (sq_nonneg (log b))]
  have h1 : 1 ≤ log b ^ 2 * (s.L : ℝ) ^ (i - k) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hl)
      (one_le_pow₀ (by exact_mod_cast (show 1 ≤ s.L by omega)))
  linarith only [hce, hsq', h1]

/-- A square of side comparable to sqrt(b) log(b)^(-12) can be doubled within the pin range. -/
theorem eventually_square (C : ℝ) (hC : 0 < C) :
    ∀ᶠ b : ℝ in atTop, 2 ≤ b ∧ 1 ≤ log b ∧
    ∃ m : ℕ, 4 ∣ m ∧ 3 ≤ m ∧
      37 * C * log b ^ 2 ≤ m ∧
      (2 * (m : ℝ)) ≤ sqrt b * log b ^ (-12 : ℤ) ∧
      b ≤ 16 * (m : ℝ)^2 * log b ^ 24 := by
  have h := Tools.eventually_log_rpow_le 14 (a := 1 / 2)
    (ε := (148 * C + 32)⁻¹) (by norm_num) (by positivity)
  filter_upwards [h, eventually_ge_atTop (2 : ℝ),
    tendsto_log_atTop.eventually_ge_atTop 1] with b h hb hl
  have hp : 0 < log b := by linarith
  rw [show (14 : ℝ) = (14 : ℕ) by norm_num, rpow_natCast, ← sqrt_eq_rpow] at h
  have h' : (148 * C + 32) * log b ^ 14 ≤ sqrt b := by
    apply (le_inv_mul_iff₀ (by positivity : 0 < 148 * C + 32)).mp h
  let x := sqrt b / (16 * log b ^ 12)
  have hx : 0 < x := by dsimp [x]; positivity
  have hx₁ : 37 * C * log b ^ 2 + 8 ≤ 4 * x := by
    have he : 4 * x = sqrt b / (4 * log b ^ 12) := by dsimp [x]; ring
    rw [he]
    apply (le_div_iff₀ (by positivity : 0 < 4 * log b ^ 12)).mpr
    have hpow : log b ^ 12 ≤ log b ^ 14 := pow_le_pow_right₀ hl (by omega)
    nlinarith only [h', hpow]
  let m := 4 * ⌈x⌉₊
  have hm : 4 * x ≤ (m : ℝ) := by
    dsimp [m]
    push_cast
    gcongr
    exact Nat.le_ceil x
  have hm' : (m : ℝ) < 4 * x + 4 := by
    dsimp [m]
    push_cast
    linarith only [Nat.ceil_lt_add_one hx.le]
  have hm₃ : 3 ≤ m := by
    have : 8 ≤ (m : ℝ) := by linarith [mul_nonneg hC.le (sq_nonneg (log b))]
    exact_mod_cast (show (3 : ℝ) ≤ m by linarith)
  refine ⟨hb, hl, m, ⟨⌈x⌉₊, rfl⟩, hm₃, by linarith, ?_, ?_⟩
  · rw [zpow_neg, show (12 : ℤ) = (12 : ℕ) by norm_num, zpow_natCast]
    have he : sqrt b * (log b ^ (12 : ℕ))⁻¹ = 16 * x := by
      dsimp [x]; ring
    rw [he]
    linarith [mul_nonneg hC.le (sq_nonneg (log b))]
  · have hs : sqrt b ≤ 4 * (m : ℝ) * log b ^ 12 := by
      apply (div_le_iff₀ (by positivity : 0 < log b ^ 12)).mp
      have he : sqrt b / log b ^ 12 = 16 * x := by dsimp [x]; ring
      rw [he]
      linarith only [hm]
    have hs' := pow_le_pow_left₀ (sqrt_nonneg b) hs 2
    rw [sq_sqrt (by linarith : 0 ≤ b)] at hs'
    nlinarith only [hs']

end SigmaModel.LocBulkLower

