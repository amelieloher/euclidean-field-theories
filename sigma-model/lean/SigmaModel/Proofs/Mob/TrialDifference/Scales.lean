module

public import SigmaModel.Statements.Mob.Trials
public import SigmaModel.Proofs.Cost.LabelOne.Scales

/-! Scale comparisons for the profile telescope (L5491–L5496, L5546–L5549). -/

public section

namespace SigmaModel.MobTrialDifference

open Real

private theorem wave_box_lower {L : ℕ} (hL : 2 ≤ L) {r b : ℝ} (hr : 0 < r)
    (hb : 0 < b) :
    r * b ^ (1 / 3 : ℝ) ≤ (L : ℝ) ^ mobWaveBoxLevel L r b := by
  have hL' : 1 < (L : ℝ) := by exact_mod_cast (show 1 < L by omega)
  have hpos : 0 < r * b ^ (1 / 3 : ℝ) := mul_pos hr (rpow_pos_of_pos hb _)
  rw [← rpow_natCast]
  exact (logb_le_iff_le_rpow hL' hpos).mp (Nat.le_ceil _)

private theorem wave_remaining_ge_one {n L : ℕ} (hn : 3 ≤ n) (hL : 2 ≤ L)
    {β r b B : ℝ} (hr : IsRemaining n β r b)
    (hB : IsRemaining n β ((L : ℝ) ^ mobWaveBoxLevel L r b) B)
    (hlarge : 2 + ((n : ℝ) - 2) * log (2 * π) ≤ B) : 1 ≤ b := by
  have hb : 0 < b := (inv_pos.mpr (by positivity : 0 < 2 * π)).trans_le hr.2.2.1
  have hπ : 1 < 2 * π := by linarith [pi_gt_three]
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hB1 : 1 < B := by nlinarith [log_pos hπ]
  have hlarge' : logLength n 1 + log (2 * π) / 3 < logLength n B := by
    have hlog := log_le_sub_one_of_pos (zero_lt_one.trans hB1)
    unfold logLength
    rw [log_one, sub_zero, mul_one]
    have hd : 0 < (n : ℝ) - 2 := by linarith
    apply (lt_div_iff₀ hd).mpr
    rw [add_mul, div_mul_cancel₀ _ hd.ne']
    nlinarith [mul_nonneg (show 0 ≤ 2 * π - 2 by linarith [pi_gt_three])
      (show 0 ≤ B - 1 by linarith),
      mul_nonneg (show 0 ≤ (n : ℝ) - 2 by linarith) (log_pos hπ).le]
  by_contra! hb₁
  have hlow := wave_box_lower hL (zero_lt_one.trans_le hr.1) hb
  have hlog := log_le_log (mul_pos (zero_lt_one.trans_le hr.1) (rpow_pos_of_pos hb _)) hlow
  rw [log_mul (by linarith [hr.1] : r ≠ 0) (rpow_pos_of_pos hb _).ne',
    log_rpow hb, log_pow] at hlog
  have hblog := log_le_log (inv_pos.mpr (by positivity : 0 < 2 * π)) hr.2.2.1
  rw [log_inv] at hblog
  have hmono := (logLength_strictMonoOn hn).monotoneOn hr.2.2.1
    (show (2 * π)⁻¹ ≤ (1 : ℝ) by
      exact inv_le_one_of_one_le₀ hπ.le) hb₁.le
  rw [hr.2.2.2] at hmono
  rw [hB.2.2.2, log_pow] at hlarge'
  linarith

/-- The wave scale statement applies to any window in the trials, once the
stiffness at the box is large. -/
theorem window_bounds (hwave : MobWaveScales.Stmt) {n L m : ℕ}
    (hn : 3 ≤ n) (hL : 2 ≤ L) {H : ℝ} (hH : 2 ≤ H) (hm : 1 ≤ m)
    {gap D₂ : ℝ} (hg : 0 < gap) (hD : 2 * gap * log L < D₂)
    (Pper : ℝ) (hP : 0 < Pper) :
    ∃ C Bmin : ℝ, 0 < C ∧ 1 < Bmin ∧
    ∀ (β r Br Pper' : ℝ) (B : ℕ → ℝ) (R J i k : ℕ),
      H ≤ β → (∀ j ≤ gridTop n L H β, IsRemaining n β ((L : ℝ) ^ j) (B j)) →
      MobTrialWindow n L m H β r D₂ Br Pper' B R J i k → Bmin ≤ B J →
      (k = 0 ∨ gap * log (B k) ≤ ((i - k : ℕ) : ℝ)) ∧
      (0 < k → (L : ℝ) ^ k ≤ r / B J ^ 2) ∧
      B k ≤ C * B J := by
  obtain ⟨C, B₀, hC, hB₀, hsc⟩ := hwave n L hn hL H hH m hm gap hg D₂ hD Pper hP
  let M := max B₀ (2 + ((n : ℝ) - 2) * log (2 * π))
  refine ⟨1 + 2 * C, M, by positivity, hB₀.trans_le (le_max_left _ _), ?_⟩
  intro β r Br Pper' B R J i k hβ hrem hwin hM
  obtain ⟨hR, hr, hBJ, _, rfl, rfl, rfl, hki, hiJ, hrect⟩ := hwin
  let J := mobWaveBoxLevel L r Br
  let i := mobWaveMiddleLevel L r (B J)
  let k := mobWaveFineLevel L i (B J) D₂
  have hJ : J ≤ gridTop n L H β := hrect.1
  have hBr := wave_remaining_ge_one hn hL hr (hrem J hJ) ((le_max_right _ _).trans hM)
  have hL' : 1 < (L : ℝ) := by exact_mod_cast (show 1 < L by omega)
  have hrs : r ≤ (L : ℝ) ^ J := by
    exact (le_mul_of_one_le_right (by linarith [hr.1])
      (one_le_rpow hBr (by norm_num))).trans
      (wave_box_lower hL (zero_lt_one.trans_le hr.1) (zero_lt_one.trans_le hBr))
  let j := ⌊logb L r⌋₊
  have hjr : (L : ℝ) ^ j ≤ r := by
    rw [← rpow_natCast]
    exact (le_logb_iff_rpow_le hL' (zero_lt_one.trans_le hr.1)).mp
      (Nat.floor_le (logb_nonneg hL' hr.1))
  have hjJ : j ≤ J := (pow_le_pow_iff_right₀ hL').mp (hjr.trans hrs)
  have hcomp := CostLabelOne.remaining_le hn (hrem j (hjJ.trans hJ)) (hrem J hJ)
    (hjr.trans hrs)
  obtain ⟨Br', hBr', hdata⟩ := hsc β r B hβ hr.1
    (hrs.trans (pow_le_pow_right₀ hL'.le hJ)) hrem
    ((le_max_left _ _).trans (hM.trans hcomp)) R hR
  have he := isRemaining_unique hn hBr' hr
  subst Br'
  obtain ⟨_, _, _, _, _, _, _, _, hdiff, _, _, hi, hk, _⟩ := hdata
  refine ⟨?_, ?_, ?_⟩
  · by_cases hk₀ : k = 0
    · exact Or.inl hk₀
    · exact Or.inr (hk (Nat.pos_of_ne_zero hk₀))
  · intro hk₀
    exact (pow_le_pow_right₀ hL'.le hki).trans (hi (by omega))
  · have hlog := log_le_sub_one_of_pos (zero_lt_one.trans hBJ)
    have h := mul_le_mul_of_nonneg_left (show 1 + log (B J) ≤ 2 * B J by linarith) hC.le
    linarith [abs_nonneg (B J - Br), le_abs_self (B k - B J), abs_nonneg (B j - B J)]

end SigmaModel.MobTrialDifference
