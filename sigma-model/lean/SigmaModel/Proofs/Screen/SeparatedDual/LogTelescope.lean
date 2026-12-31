module

public import SigmaModel.Statements.Screen.Pair
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
`ScreenLogTelescope.Stmt` at L5966–L5969, with the stronger weight used for the tensor estimates.


-/

public section

namespace SigmaModel

private theorem log_val {L : ℕ} (hL : 2 ≤ L) (J i : ℕ) (hi : i ≤ J) :
    screenLog (L ^ J : ℕ) ((L : ℝ) ^ i) = 1 + ((J - i : ℕ) : ℝ) * Real.log L := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hl : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ L))
  have h : ((L ^ J : ℕ) : ℝ) / (L : ℝ) ^ i = (L : ℝ) ^ (J - i) := by
    push_cast
    rw [div_eq_iff (by positivity), ← pow_add, Nat.sub_add_cancel hi]
  rw [screenLog, h, Real.log_pow, max_eq_right (by positivity)]

private theorem log_min {L : ℕ} (hL : 2 ≤ L) (J j : ℕ) :
    screenLog (L ^ J : ℕ) ((L : ℝ) ^ j) = screenLog (L ^ J : ℕ) ((L : ℝ) ^ (min J j)) := by
  rcases le_total J j with h | h
  · rw [min_eq_left h, log_val hL J J le_rfl]
    have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
    have h1 : ((L ^ J : ℕ) : ℝ) / (L : ℝ) ^ j ≤ 1 := by
      push_cast
      rw [div_le_one (by positivity)]
      exact pow_le_pow_right₀ hL1 h
    rw [screenLog, max_eq_left (Real.log_nonpos (by positivity) h1)]
    simp
  · rw [min_eq_right h]

private theorem log_term_le {L : ℕ} (hL : 2 ≤ L) {J i k : ℕ} (hiJ : i ≤ J) (hk : k ≤ i) :
    ((L : ℝ) ^ k)⁻¹ * screenLog (L ^ J : ℕ) ((L : ℝ) ^ (i - k)) ^ 2 ≤
      16 * screenLog (L ^ J : ℕ) ((L : ℝ) ^ i) ^ 2 * (3 / 4) ^ k := by
  set b := screenLog (L ^ J : ℕ) ((L : ℝ) ^ i) with hb
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hl : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  have hb1 : 1 ≤ b := by
    rw [hb, log_val hL J i hiJ]
    have : 0 ≤ ((J - i : ℕ) : ℝ) * Real.log L := by positivity
    linarith
  set x := (k : ℝ) * Real.log L with hx
  have hx0 : 0 ≤ x := by positivity
  have h1 : screenLog (L ^ J : ℕ) ((L : ℝ) ^ (i - k)) = b + x := by
    rw [hb, log_val hL J i hiJ, log_val hL J (i - k) ((Nat.sub_le i k).trans hiJ),
      show J - (i - k) = (J - i) + k by omega, Nat.cast_add]
    ring
  have h2 : b + x ≤ b * (4 * Real.exp (x / 4)) := by
    have := Real.add_one_le_exp (x / 4)
    nlinarith
  have h3 : (L : ℝ) ^ k = Real.exp x := by
    rw [hx, ← Real.log_pow, Real.exp_log (by positivity)]
  have h4 : Real.exp (-(x / 2)) ≤ (3 / 4) ^ k := by
    have : Real.exp (-(x / 2)) = Real.exp (-(Real.log L / 2)) ^ k := by
      rw [← Real.exp_nat_mul]; congr 1; rw [hx]; ring
    rw [this]
    refine pow_le_pow_left₀ (Real.exp_pos _).le ?_ k
    have h5 : Real.exp (-(Real.log L / 2)) ^ 2 = (L : ℝ)⁻¹ := by
      have harg : ((2 : ℕ) : ℝ) * -(Real.log L / 2) = -Real.log L := by
        push_cast
        ring
      rw [← Real.exp_nat_mul, harg, Real.exp_neg, Real.exp_log hL0]
    have h6 : (L : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hL2
    nlinarith [Real.exp_pos (-(Real.log L / 2))]
  rw [h1, h3]
  calc (Real.exp x)⁻¹ * (b + x) ^ 2
      ≤ (Real.exp x)⁻¹ * (b * (4 * Real.exp (x / 4))) ^ 2 := by
        gcongr
    _ = 16 * b ^ 2 * Real.exp (-(x / 2)) := by
        rw [← Real.exp_neg]
        have : Real.exp (-x) * (Real.exp (x / 4)) ^ 2 = Real.exp (-(x / 2)) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
        rw [← this]; ring
    _ ≤ _ := by gcongr

theorem ScreenLogTelescope.proof : ScreenLogTelescope.Stmt := by
  intro L hL
  refine ⟨64, by norm_num, fun J j => ?_⟩
  rw [log_min hL J j]
  set i := min J j
  set b := screenLog (L ^ J : ℕ) ((L : ℝ) ^ i)
  have hterm (k : ℕ) (hk : k ∈ Finset.range (i + 1)) := log_term_le hL
    (min_le_left J j) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  have hg : ∑ k ∈ Finset.range (i + 1), (3 / 4 : ℝ) ^ k ≤ 4 := by
    have hg := summable_geometric_of_lt_one (r := (3 / 4 : ℝ)) (by norm_num) (by norm_num)
    have := hg.sum_le_tsum (Finset.range (i + 1)) (fun _ _ => by positivity)
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at this
    norm_num at this ⊢
    exact this
  nlinarith [sq_nonneg b]

end SigmaModel
