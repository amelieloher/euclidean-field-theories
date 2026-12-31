module

public import SigmaModel.Statements.Mob.Trials
public import SigmaModel.Proofs.Cost.LabelOne.Scales

/-! Scale comparisons for MobConditionalLower, L5485–L5496. -/

public section

namespace SigmaModel.MobLower

open Real

private theorem wave_box_lower {L : ℕ} (hL : 2 ≤ L) {r b : ℝ}
    (hr : 0 < r) (hb : 0 < b) :
    r*b^(1/3:ℝ) ≤ (L:ℝ)^mobWaveBoxLevel L r b := by
  have hL' : 1 < (L:ℝ) := by exact_mod_cast (show 1 < L by omega)
  rw [← rpow_natCast]
  exact (logb_le_iff_le_rpow hL' (by positivity)).mp (Nat.le_ceil _)

private theorem remaining_wave_ge_one {n L : ℕ} (hn : 3 ≤ n) (hL : 2 ≤ L)
    {β r b B : ℝ} (hr : IsRemaining n β r b)
    (hB : IsRemaining n β ((L:ℝ)^mobWaveBoxLevel L r b) B)
    (hlarge : logLength n 1 + log (2*π)/3 < logLength n B) : 1 ≤ b := by
  have hb : 0 < b := (inv_pos.mpr (by positivity : 0 < 2*π)).trans_le hr.2.2.1
  by_contra! hb₁
  have hlow := wave_box_lower hL (zero_lt_one.trans_le hr.1) hb
  have hlog := log_le_log (mul_pos (zero_lt_one.trans_le hr.1) (rpow_pos_of_pos hb _)) hlow
  rw [log_mul (by linarith [hr.1] : r ≠ 0) (rpow_pos_of_pos hb _).ne', log_rpow hb] at hlog
  have hblog := log_le_log (inv_pos.mpr (by positivity : 0 < 2*π)) hr.2.2.1
  rw [log_inv] at hblog
  have hmono := (logLength_strictMonoOn hn).monotoneOn hr.2.2.1
    (show (2*π)⁻¹ ≤ (1:ℝ) by
      apply inv_le_one_of_one_le₀
      linarith [pi_gt_three]) hb₁.le
  rw [hr.2.2.2] at hmono
  rw [hB.2.2.2] at hlarge
  linarith

/-- Reorient the scale statement to a hypothesis at the wave box itself. -/
theorem wave_scales (hwaves : MobWaveScales.Stmt) {n L m : ℕ} (hn : 3 ≤ n)
    (hL : 2 ≤ L) {H : ℝ} (hH : 2 ≤ H) (hm : 1 ≤ m) {gap D₂ : ℝ}
    (hgap : 0 < gap) (hD₂ : 2*gap*log L < D₂) (Pper : ℝ) (hP : 0 < Pper) :
    ∃ C Bmin : ℝ, 0 < C ∧ 1 < Bmin ∧
    ∀ (β r b : ℝ) (B : ℕ → ℝ) (R : ℕ),
      H ≤ β → IsFullWeakPeriod n L m H β R → IsRemaining n β r b →
      (∀ i ≤ gridTop n L H β, IsRemaining n β ((L:ℝ)^i) (B i)) →
      let J := mobWaveBoxLevel L r b
      let i := mobWaveMiddleLevel L r (B J)
      let k := mobWaveFineLevel L i (B J) D₂
      Bmin ≤ B J → MobRectWindow L (gridTop n L H β) J R R (B J) Pper →
      MobTrialWindow n L m H β r D₂ b Pper B R J i k ∧
      r/(L:ℝ)^J ≤ C*mobEpsilon (B J) ∧ (L:ℝ)^J/r ≤ C/mobEpsilon (B J) := by
  obtain ⟨C, B₀, hC, hB₀, hsc⟩ := hwaves n L hn hL H hH m hm gap hgap D₂ hD₂ Pper hP
  have hL' : 1 < (L:ℝ) := by exact_mod_cast (show 1 < L by omega)
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hπ : 1 < 2*π := by linarith [pi_gt_three]
  let b₀ := max B₀ (2+((n:ℝ)-2)*log (2*π))
  have hb₀ : 1 < b₀ := hB₀.trans_le (le_max_left _ _)
  refine ⟨C, b₀, hC, hb₀, ?_⟩
  intro β r b B R hβ hR hr hrem J i k hb hwin
  have hBJ : 1 < B J := hb₀.trans_le hb
  have hlarge : logLength n 1 + log (2*π)/3 < logLength n (B J) := by
    have hlog := log_le_sub_one_of_pos (zero_lt_one.trans hBJ)
    have hK : 2+((n:ℝ)-2)*log (2*π) ≤ B J := (le_max_right _ _).trans hb
    have hlogpos := log_pos hπ
    unfold logLength
    rw [log_one, sub_zero, mul_one]
    have hd : 0 < (n:ℝ)-2 := by linarith
    apply (lt_div_iff₀ hd).mpr
    rw [add_mul, div_mul_cancel₀ _ hd.ne']
    nlinarith [mul_nonneg (show 0 ≤ 2*π-2 by linarith [pi_gt_three])
      (show 0 ≤ B J-1 by linarith),
      mul_nonneg (show 0 ≤ (n:ℝ)-2 by linarith) hlogpos.le]
  have hb₁ := remaining_wave_ge_one hn hL hr (hrem J hwin.1) hlarge
  have hlower := wave_box_lower hL (zero_lt_one.trans_le hr.1) (zero_lt_one.trans_le hb₁)
  have hrs : r ≤ (L:ℝ)^J := (le_mul_of_one_le_right (by linarith [hr.1])
    (one_le_rpow hb₁ (by norm_num))).trans hlower
  have hrN := hrs.trans (pow_le_pow_right₀ hL'.le hwin.1)
  let j := ⌊logb L r⌋₊
  have hjr : (L:ℝ)^j ≤ r := by
    rw [← rpow_natCast]
    exact (le_logb_iff_rpow_le hL' (zero_lt_one.trans_le hr.1)).mp
      (Nat.floor_le (logb_nonneg hL' hr.1))
  have hjJ : j ≤ J := (pow_le_pow_iff_right₀ hL').mp (hjr.trans hrs)
  have hcomp := CostLabelOne.remaining_le hn (hrem j (hjJ.trans hwin.1))
    (hrem J hwin.1) (hjr.trans hrs)
  have hb₀j : B₀ ≤ B j := (le_max_left _ _).trans (hb.trans hcomp)
  obtain ⟨b', hb', hbounds⟩ := hsc β r B hβ hr.1 hrN hrem hb₀j R hR
  have he := isRemaining_unique hn hb' hr
  subst b'
  obtain ⟨hki, hij, hjJ', hJN, hbJ', h2r, hR', hmar, hdiff, hrS, hSr, _⟩ := hbounds
  exact ⟨⟨hR, hr, hBJ, by nlinarith [log_pos hL'], rfl, rfl, rfl,
    hki, hij.trans hjJ', hwin⟩, hrS, hSr⟩

end SigmaModel.MobLower
