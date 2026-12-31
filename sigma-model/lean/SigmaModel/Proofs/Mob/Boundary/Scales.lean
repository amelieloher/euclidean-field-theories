module

public import SigmaModel.Statements.Mob.Trials
public import SigmaModel.Proofs.Cost.LabelOne.Scales

/-!
# Scales for the boundary-strip estimate

L5485–L5489 and L5578–L5592. The radius of the pair is smaller than the side
of a level-`floor(log_L r)` cell, while the trace radius of that cell is smaller
than the radius of the pair.
-/

public section

namespace SigmaModel.MobBoundary

open Real

private theorem wave_box_lower {L : ℕ} (hL : 2 ≤ L) {r b : ℝ} (hr : 0 < r)
    (hb : 0 < b) :
    r * b ^ (1 / 3 : ℝ) ≤ (L : ℝ) ^ mobWaveBoxLevel L r b := by
  have hL' : 1 < (L : ℝ) := by exact_mod_cast (show 1 < L by omega)
  have hpos : 0 < r * b ^ (1 / 3 : ℝ) := mul_pos hr (rpow_pos_of_pos hb _)
  rw [← rpow_natCast]
  exact (logb_le_iff_le_rpow hL' hpos).mp (Nat.le_ceil _)

private theorem remaining_wave_ge_one {n L : ℕ} (hn : 3 ≤ n) (hL : 2 ≤ L)
    {β r b B : ℝ} (hr : IsRemaining n β r b)
    (hB : IsRemaining n β ((L : ℝ) ^ mobWaveBoxLevel L r b) B)
    (hlarge : logLength n 1 + log (2 * π) / 3 < logLength n B) :
    1 ≤ b := by
  have hb : 0 < b := (inv_pos.mpr (by positivity : 0 < 2 * π)).trans_le hr.2.2.1
  by_contra! hb₁
  have hlow := wave_box_lower hL (zero_lt_one.trans_le hr.1) hb
  have hs : 0 < (L : ℝ) ^ mobWaveBoxLevel L r b := by positivity
  have hlog := log_le_log (mul_pos (zero_lt_one.trans_le hr.1) (rpow_pos_of_pos hb _)) hlow
  rw [log_mul (by linarith [hr.1] : r ≠ 0) (rpow_pos_of_pos hb _).ne',
    log_rpow hb] at hlog
  have hblog := log_le_log (inv_pos.mpr (by positivity : 0 < 2 * π)) hr.2.2.1
  rw [log_inv] at hblog
  have hmono := (logLength_strictMonoOn hn).monotoneOn hr.2.2.1
    (show (2 * π)⁻¹ ≤ (1 : ℝ) by
      apply inv_le_one_of_one_le₀
      linarith [pi_gt_three]) hb₁.le
  rw [hr.2.2.2] at hmono
  rw [hB.2.2.2] at hlarge
  linarith

/-- Geometric and stiffness comparisons at the grid scale directly below the wave length.
The constant can depend on the fixed grid, but the threshold follows the margin. -/
theorem boundary_scales (hwaves : MobWaveScales.Stmt) {n L m : ℕ} (hn : 3 ≤ n)
    (hL : 2 ≤ L) {H : ℝ} (hH : 2 ≤ H) (hm : 1 ≤ m) (Pper : ℝ) (hP : 0 < Pper) :
    ∃ C Bmin : ℝ, 0 < C ∧ 1 < Bmin ∧
    ∀ (β r b : ℝ) (B : ℕ → ℝ) (R : ℕ),
      H ≤ β → IsFullWeakPeriod n L m H β R →
      IsRemaining n β r b →
      (∀ i ≤ gridTop n L H β, IsRemaining n β ((L : ℝ) ^ i) (B i)) →
      let J := mobWaveBoxLevel L r b
      let j := ⌊logb L r⌋₊
      Bmin ≤ B J → J ≤ gridTop n L H β →
      j ≤ J ∧
      (L : ℝ) ^ j ≤ r ∧ r < (L : ℝ) * (L : ℝ) ^ j ∧
      0 < r * mobEpsilon (B J) ∧ r * mobEpsilon (B J) ≤ (L : ℝ) ^ j ∧
      (L : ℝ) ^ j / B j ≤ r * mobEpsilon (B J) ∧
      B J ≤ B j ∧ B j ≤ C * B J ∧
      r / (L : ℝ) ^ J ≤ C * mobEpsilon (B J) := by
  obtain ⟨C, B₀, hC, hB₀, hsc⟩ := hwaves n L hn hL H hH m hm 1 zero_lt_one
    (2 * log L + 1) (by linarith) Pper hP
  have hL' : 1 < (L : ℝ) := by exact_mod_cast (show 1 < L by omega)
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hπ : 1 < 2 * π := by linarith [pi_gt_three]
  let b₀ := max (max B₀ ((L : ℝ) ^ 3)) (2 + ((n : ℝ) - 2) * log (2 * π))
  have hb₀ : 1 < b₀ := hB₀.trans_le ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨max C (1 + 2 * C), b₀, by positivity, hb₀, ?_⟩
  intro β r b B R hβ hR hr hrem J j hb hJ
  have hBJ : 1 < B J := hb₀.trans_le hb
  have hlarge : logLength n 1 + log (2 * π) / 3 < logLength n (B J) := by
    have hlog := log_le_sub_one_of_pos (zero_lt_one.trans hBJ)
    have hK : 2 + ((n : ℝ) - 2) * log (2 * π) ≤ B J := (le_max_right _ _).trans hb
    have hlogpos := log_pos hπ
    unfold logLength
    rw [log_one, sub_zero, mul_one]
    have hd : 0 < (n : ℝ) - 2 := by linarith
    apply (lt_div_iff₀ hd).mpr
    rw [add_mul, div_mul_cancel₀ _ hd.ne']
    nlinarith [mul_nonneg (show 0 ≤ 2 * π - 2 by linarith [pi_gt_three])
      (show 0 ≤ B J - 1 by linarith),
      mul_nonneg (show 0 ≤ (n : ℝ) - 2 by linarith) hlogpos.le]
  have hb₁ := remaining_wave_ge_one hn hL hr (hrem J hJ) hlarge
  have hlower := wave_box_lower hL (zero_lt_one.trans_le hr.1) (zero_lt_one.trans_le hb₁)
  have hrs : r ≤ (L : ℝ) ^ J := by
    exact (le_mul_of_one_le_right (by linarith [hr.1])
      (one_le_rpow hb₁ (by norm_num))).trans hlower
  have hrN := hrs.trans (pow_le_pow_right₀ hL'.le hJ)
  have hlogr : 0 ≤ logb L r := logb_nonneg hL' hr.1
  have hjr : (L : ℝ) ^ j ≤ r := by
    rw [← rpow_natCast]
    exact (le_logb_iff_rpow_le hL' (zero_lt_one.trans_le hr.1)).mp (Nat.floor_le hlogr)
  have hrj : r < (L : ℝ) * (L : ℝ) ^ j := by
    rw [mul_comm, ← pow_succ, ← rpow_natCast, Nat.cast_succ]
    exact (logb_lt_iff_lt_rpow hL' (zero_lt_one.trans_le hr.1)).mp (Nat.lt_floor_add_one _)
  have hjJ : j ≤ J := by
    exact (pow_le_pow_iff_right₀ hL').mp (hjr.trans hrs)
  have hjN := hjJ.trans hJ
  have hcomp := CostLabelOne.remaining_le hn (hrem j hjN) (hrem J hJ) (hjr.trans hrs)
  have hb₀j : B₀ ≤ B j :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans (hb.trans hcomp)
  obtain ⟨b', hb', hbounds⟩ := hsc β r B hβ hr.1 hrN hrem hb₀j R hR
  have he := isRemaining_unique hn hb' hr
  subst b'
  have hratio := hbounds.2.2.2.2.2.2.2.2.2.1
  have hdiff := hbounds.2.2.2.2.2.2.2.2.1
  have hb_cube : (L : ℝ) ^ 3 ≤ B J :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans hb
  have hε : 0 < mobEpsilon (B J) := rpow_pos_of_pos (zero_lt_one.trans hBJ) _
  have hεL : (L : ℝ) * mobEpsilon (B J) ≤ 1 := by
    unfold mobEpsilon
    rw [rpow_neg (by positivity : 0 ≤ B J), mul_inv_le_iff₀ (by positivity)]
    have h := rpow_le_rpow (by positivity : 0 ≤ (L : ℝ) ^ 3) hb_cube
      (by norm_num : 0 ≤ (1 / 3 : ℝ))
    rw [← rpow_natCast, ← rpow_mul (by positivity : 0 ≤ (L : ℝ))] at h
    norm_num at h
    simpa only [one_mul] using h
  have hεinv : (B J)⁻¹ ≤ mobEpsilon (B J) := by
    rw [mobEpsilon, ← rpow_neg_one]
    exact rpow_le_rpow_of_exponent_le hBJ.le (by norm_num)
  refine ⟨hjJ, hjr, hrj, mul_pos (zero_lt_one.trans_le hr.1) hε, ?_, ?_, hcomp, ?_, ?_⟩
  · calc
      r * mobEpsilon (B J) ≤ ((L : ℝ) * (L : ℝ) ^ j) * mobEpsilon (B J) :=
        mul_le_mul_of_nonneg_right hrj.le hε.le
      _ = (L : ℝ) ^ j * ((L : ℝ) * mobEpsilon (B J)) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hεL
  · rw [div_eq_mul_inv]
    exact mul_le_mul hjr ((inv_anti₀ (zero_lt_one.trans hBJ) hcomp).trans hεinv)
      (inv_nonneg.mpr ((zero_lt_one.trans hBJ).le.trans hcomp)) (by linarith [hr.1])
  · have hdiff' : B j - B J ≤ C * (1 + log (B J)) := by
      linarith [abs_nonneg (B J - b), abs_nonneg (B (mobWaveFineLevel L
        (mobWaveMiddleLevel L r (B J)) (B J) (2 * log L + 1)) - B J),
        le_abs_self (B j - B J)]
    have hlog := log_le_sub_one_of_pos (zero_lt_one.trans hBJ)
    have he : 1 + log (B J) ≤ 2 * B J := by linarith
    have h := mul_le_mul_of_nonneg_left he hC.le
    exact (show B j ≤ (1 + 2 * C) * B J by linarith).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  · exact hratio.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hε.le)

end SigmaModel.MobBoundary

