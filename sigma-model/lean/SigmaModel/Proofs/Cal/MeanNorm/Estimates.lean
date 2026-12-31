module

public import SigmaModel.Defs.Scales
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Elementary estimates for `CalMeanNorm` (P2:L5097–5103)
Two strengths with nearby lengths differ by a constant; a power of a ratio near one is near one;
the room above a level makes the torus long for the tower of Paper 1.
-/

public section

open Real

namespace SigmaModel.CalMeanNorm

/-- `(n-2) Φ(b) ≥ 5 b` for `b ≥ 1`. -/
theorem five_mul_le {n : ℕ} (hn : 3 ≤ n) {b : ℝ} (hb : 1 ≤ b) :
    5 * b ≤ ((n : ℝ) - 2) * logLength n b := by
  have hn' : (n : ℝ) - 2 ≠ 0 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have h1 := log_le_sub_one_of_pos (show 0 < b by linarith)
  have h2 := mul_le_mul_of_nonneg_right pi_gt_three.le (show 0 ≤ b by linarith)
  rw [logLength, mul_div_cancel₀ _ hn']
  linarith

/-- `(n-2) Φ(b) ≤ 2π b` for `b ≥ 1`. -/
theorem le_two_pi_mul {n : ℕ} (hn : 3 ≤ n) {b : ℝ} (hb : 1 ≤ b) :
    ((n : ℝ) - 2) * logLength n b ≤ 2 * π * b := by
  have hn' : (n : ℝ) - 2 ≠ 0 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  rw [logLength, mul_div_cancel₀ _ hn']
  linarith [log_nonneg hb]

theorem logLength_nonneg {n : ℕ} (hn : 3 ≤ n) {b : ℝ} (hb : 1 ≤ b) : 0 ≤ logLength n b := by
  have hn' : (0 : ℝ) < (n : ℝ) - 2 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  exact nonneg_of_mul_nonneg_right
    ((show (0 : ℝ) ≤ 5 * b by linarith).trans (five_mul_le hn hb)) hn'

theorem logLength_le {n : ℕ} (hn : 3 ≤ n) {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    logLength n a ≤ logLength n b := by
  have h1 : (2 * π)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [pi_gt_three])
  exact (logLength_strictMonoOn hn).monotoneOn (h1.trans ha) (h1.trans (ha.trans hab)) hab

private theorem abs_log_sub_le {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    |log x - log y| ≤ |x - y| := by
  have key : ∀ u v : ℝ, 1 ≤ u → u ≤ v → log v - log u ≤ v - u := by
    intro u v hu huv
    have hu0 : 0 < u := by linarith
    have hv0 : 0 < v := by linarith
    have h := log_le_sub_one_of_pos (div_pos hv0 hu0)
    rw [log_div hv0.ne' hu0.ne'] at h
    refine h.trans ?_
    rw [div_sub_one hu0.ne', div_le_iff₀ hu0]
    nlinarith
  rcases le_total x y with h | h
  · rw [abs_sub_comm, abs_sub_comm x, abs_of_nonneg (sub_nonneg.mpr (log_le_log (by linarith) h)),
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact key x y hx h
  · rw [abs_of_nonneg (sub_nonneg.mpr (log_le_log (by linarith) h)),
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact key y x hy h

/-- Two strengths whose lengths differ by at most `C₁` differ by a constant, once one of them is
large. -/
theorem strength_close {n : ℕ} (hn : 3 ≤ n) {b B C₁ : ℝ} (hb : 1 ≤ b) (hB : (2 * π)⁻¹ ≤ B)
    (hbig : ((n : ℝ) - 2) * C₁ + 2 * π < 5 * b)
    (h : |logLength n b - logLength n B| ≤ C₁) : |b - B| ≤ ((n : ℝ) - 2) * C₁ / 5 := by
  have hn' : (0 : ℝ) < (n : ℝ) - 2 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hC : ((n : ℝ) - 2) * (logLength n b - logLength n B) ≤ ((n : ℝ) - 2) * C₁ :=
    mul_le_mul_of_nonneg_left (le_abs_self _ |>.trans h) hn'.le
  have hB1 : 1 ≤ B := by
    by_contra! hlt
    have h1 : (2 * π)⁻¹ ≤ (1 : ℝ) := inv_le_one_of_one_le₀ (by linarith [pi_gt_three])
    have h2 := logLength_strictMonoOn hn hB h1 hlt
    have h3 : ((n : ℝ) - 2) * logLength n 1 = 2 * π := by
      rw [logLength, mul_div_cancel₀ _ hn'.ne', log_one]
      ring
    have h4 := mul_lt_mul_of_pos_left h2 hn'
    have h5 := five_mul_le hn hb
    linarith
  have hsub : ((n : ℝ) - 2) * (logLength n b - logLength n B) =
      2 * π * (b - B) - (log b - log B) := by
    rw [logLength, logLength, ← sub_div, mul_div_cancel₀ _ hn'.ne']
    ring
  have h1 : |2 * π * (b - B) - (log b - log B)| ≤ ((n : ℝ) - 2) * C₁ := by
    rw [← hsub, abs_mul, abs_of_pos hn']
    exact mul_le_mul_of_nonneg_left h hn'.le
  have h2 : 2 * π * |b - B| - |log b - log B| ≤ |2 * π * (b - B) - (log b - log B)| := by
    have h := abs_sub_abs_le_abs_sub (2 * π * (b - B)) (log b - log B)
    rwa [abs_mul, abs_of_pos two_pi_pos] at h
  have h3 := abs_log_sub_le hb hB1
  have h4 := mul_le_mul_of_nonneg_right pi_gt_three.le (abs_nonneg (b - B))
  linarith

/-- A power of a number near one is near one. -/
theorem abs_rpow_sub_one_le {t ν ε : ℝ} (ht : |t - 1| ≤ ε) (hε : ε ≤ 1 / 2)
    (hν : 2 * |ν| * ε ≤ 1) : |t ^ ν - 1| ≤ 4 * |ν| * ε := by
  have h1 := abs_le.mp ht
  have ht0 : 0 < t := by linarith
  have hlog : |log t| ≤ 2 * ε := by
    rw [abs_le]
    constructor
    · have h2 := one_sub_inv_le_log_of_pos ht0
      have h3 : -(2 * ε) ≤ 1 - t⁻¹ := by
        have h4 : 1 - t⁻¹ = (t - 1) / t := by field_simp
        rw [h4, le_div_iff₀ ht0]
        nlinarith [(abs_nonneg (t - 1)).trans ht]
      exact h3.trans h2
    · have h2 := log_le_sub_one_of_pos ht0
      linarith [(abs_nonneg (t - 1)).trans ht]
  have h5 : |log t * ν| ≤ 2 * |ν| * ε := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hlog (abs_nonneg ν)).trans_eq (by ring)
  rw [rpow_def_of_pos ht0]
  refine (abs_exp_sub_one_le (h5.trans hν)).trans ?_
  linarith

/-- The room above a level makes the torus long at every finer level of the tower: the required
length grows only like the square of the logarithm of the strength. -/
theorem long_side {A b X : ℝ} {L m depth d : ℕ} (hA : 0 ≤ A) (hL : 4 ≤ L) (hm : 1 ≤ m)
    (hb : 1 ≤ b) (hbA : 32 * A ≤ b) (hX : 1 ≤ X) (hXb : X ≤ (2 + b) * (2 + d))
    (hroom : (2 + b) ^ 2 ≤ (L : ℝ) ^ depth) :
    A * (⌈log X ^ 2⌉₊ : ℝ) ≤ (L : ℝ) ^ d * ((m : ℝ) * (L : ℝ) ^ depth) := by
  set l := log (2 + b) with hl
  have hl1 : 1 ≤ l := by
    rw [hl, le_log_iff_exp_le (by linarith)]
    linarith [exp_one_lt_d9]
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hlX : log X ≤ (2 + d) * l := by
    have h1 := log_le_log (by linarith) hXb
    rw [log_mul (by positivity) (by positivity)] at h1
    have h2 := log_le_sub_one_of_pos (show (0 : ℝ) < 2 + d by positivity)
    nlinarith
  have hlX0 := log_nonneg hX
  have hsq : log X ^ 2 ≤ (2 + d) ^ 2 * l ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hlX0 hlX 2
  have hone : 1 ≤ (2 + d : ℝ) ^ 2 * l ^ 2 := by
    have h1 : (1 : ℝ) ≤ (2 + d) ^ 2 := one_le_pow₀ (by linarith)
    have h2 : 1 ≤ l ^ 2 := one_le_pow₀ hl1
    nlinarith
  have hceil : (⌈log X ^ 2⌉₊ : ℝ) ≤ 2 * ((2 + d) ^ 2 * l ^ 2) := by
    have h := Nat.ceil_lt_add_one (sq_nonneg (log X))
    linarith
  have hpow : (2 + d : ℝ) ^ 2 ≤ 4 * (L : ℝ) ^ d := by
    have h1 : (1 + d : ℝ) ≤ 2 ^ d := by
      have h := Nat.lt_two_pow_self (n := d)
      have h' : d + 1 ≤ 2 ^ d := by omega
      rw [add_comm]
      exact_mod_cast h'
    have h2 : (2 + d : ℝ) ≤ 2 * 2 ^ d := by linarith
    have h3 : ((2 : ℝ) ^ d) ^ 2 ≤ (L : ℝ) ^ d := by
      rw [← pow_mul, mul_comm, pow_mul]
      exact pow_le_pow_left₀ (by positivity) (by norm_num; exact_mod_cast hL) d
    have h4 := pow_le_pow_left₀ (show (0 : ℝ) ≤ 2 + d by positivity) h2 2
    nlinarith
  have hlsq : l ^ 2 ≤ 4 * (2 + b) := by
    have h := log_le_rpow_div (show (0 : ℝ) ≤ 2 + b by linarith) (show (0 : ℝ) < 1 / 2 by norm_num)
    rw [← sqrt_eq_rpow, ← hl] at h
    have h2 := pow_le_pow_left₀ (by linarith : 0 ≤ l) h 2
    rw [div_pow, sq_sqrt (by linarith : 0 ≤ 2 + b)] at h2
    exact h2.trans_eq (by ring)
  calc A * (⌈log X ^ 2⌉₊ : ℝ)
      ≤ A * (2 * ((4 * (L : ℝ) ^ d) * (4 * (2 + b)))) := by
        refine mul_le_mul_of_nonneg_left (hceil.trans ?_) hA
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        exact mul_le_mul hpow hlsq (sq_nonneg _) (by positivity)
    _ = (L : ℝ) ^ d * ((32 * A) * (2 + b)) := by ring
    _ ≤ (L : ℝ) ^ d * ((2 + b) * (2 + b)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    _ ≤ (L : ℝ) ^ d * ((m : ℝ) * (L : ℝ) ^ depth) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
        rw [← sq]
        exact hroom.trans (le_mul_of_one_le_left (by positivity) h1)

/-- `B₀ log(2+b) ≤ depth` with `B₀ = k / log L` gives `(2+b)^k ≤ L^depth`. -/
theorem room_pow {b k : ℝ} {L depth : ℕ} (hb : 0 ≤ b) (hL : 2 ≤ L)
    (h : k / log L * log (2 + b) ≤ depth) : (2 + b) ^ k ≤ (L : ℝ) ^ depth := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hlog : 0 < log (L : ℝ) := log_pos (by exact_mod_cast (show 1 < L by omega))
  rw [rpow_def_of_pos (by linarith), ← rpow_natCast, rpow_def_of_pos hL0, exp_le_exp]
  rw [div_mul_eq_mul_div, div_le_iff₀ hlog] at h
  linarith

end SigmaModel.CalMeanNorm
