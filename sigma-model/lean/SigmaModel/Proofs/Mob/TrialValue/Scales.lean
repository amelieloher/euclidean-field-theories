module

public import SigmaModel.Statements.Mob.Trials
public import SigmaModel.Proofs.Spin.Prediction.Scales

/-! Scale and amplitude comparisons for MobTrialValue, L5485–L5496 and L5531. -/

public section

namespace SigmaModel.MobTrialValueTools

open Real

private theorem remaining_wave_ge_one {n L : ℕ} (hn : 3 ≤ n) (hL : 2 ≤ L)
    {β r b B : ℝ} (hr : IsRemaining n β r b)
    (hB : IsRemaining n β ((L : ℝ) ^ mobWaveBoxLevel L r b) B)
    (hlarge : logLength n 1 + log (2 * π) / 3 < logLength n B) : 1 ≤ b := by
  have hL' : 1 < (L : ℝ) := by exact_mod_cast (show 1 < L by omega)
  have hb : 0 < b := (inv_pos.mpr (by positivity : 0 < 2 * π)).trans_le hr.2.2.1
  have hlow : r * b ^ (1 / 3 : ℝ) ≤ (L : ℝ) ^ mobWaveBoxLevel L r b := by
    rw [← rpow_natCast]
    exact (logb_le_iff_le_rpow hL' (mul_pos (zero_lt_one.trans_le hr.1)
      (rpow_pos_of_pos hb _))).mp (Nat.le_ceil _)
  by_contra! hb₁
  have hlog := log_le_log (mul_pos (zero_lt_one.trans_le hr.1) (rpow_pos_of_pos hb _)) hlow
  rw [log_mul (by linarith [hr.1] : r ≠ 0) (rpow_pos_of_pos hb _).ne', log_rpow hb] at hlog
  have hblog := log_le_log (inv_pos.mpr (by positivity : 0 < 2 * π)) hr.2.2.1
  rw [log_inv] at hblog
  have hmono := (logLength_strictMonoOn hn).monotoneOn hr.2.2.1
    (show (2 * π)⁻¹ ≤ (1 : ℝ) by
      apply inv_le_one_of_one_le₀
      linarith [pi_gt_three]) hb₁.le
  rw [hr.2.2.2] at hmono
  rw [hB.2.2.2] at hlarge
  linarith

/-- Apply the wave-scale statement at a fixed margin, so the comparison constant is
independent of the margin subsequently used for the observation estimates. -/
theorem trial_scales (hwaves : MobWaveScales.Stmt) {n L m : ℕ} (hn : 3 ≤ n)
    (hL : 2 ≤ L) {H : ℝ} (hH : 2 ≤ H) (hm : 1 ≤ m) {gap D₂ : ℝ}
    (hgap : 0 < gap) (hD₂ : 2 * gap * log L < D₂) :
    ∃ K T : ℝ, 1 ≤ K ∧ 1 < T ∧
    ∀ (β r b Pper : ℝ) (B : ℕ → ℝ) (R J i k : ℕ), H ≤ β →
      MobTrialWindow n L m H β r D₂ b Pper B R J i k →
      (∀ l ≤ gridTop n L H β, IsRemaining n β ((L : ℝ) ^ l) (B l)) →
      T ≤ B J →
      (∀ l ≤ J, B J ≤ B l) ∧ B k ≤ K * B J ∧
      (i = 0 ∨ (L : ℝ) ^ i ≤ r / (B J) ^ 2) ∧
      (k = 0 ∨ gap * log (B k) ≤ ((i - k : ℕ) : ℝ)) := by
  obtain ⟨C, B₀, hC, hB₀, hsc⟩ := hwaves n L hn hL H hH m hm gap hgap D₂ hD₂ 1
    zero_lt_one
  have hL' : 1 < (L : ℝ) := by exact_mod_cast (show 1 < L by omega)
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  let T := max B₀ (2 + ((n : ℝ) - 2) * log (2 * π))
  have hT : 1 < T := hB₀.trans_le (le_max_left _ _)
  refine ⟨1 + C, T, by linarith, hT, ?_⟩
  intro β r b Pper B R J i k hβ hw hrem hB
  obtain ⟨hR, hr, hBJ, _, rfl, rfl, rfl, hki, hiJ, hwin⟩ := hw
  let J := mobWaveBoxLevel L r b
  let i := mobWaveMiddleLevel L r (B J)
  let k := mobWaveFineLevel L i (B J) D₂
  have hlarge : logLength n 1 + log (2 * π) / 3 < logLength n (B J) := by
    have hlog := log_le_sub_one_of_pos (zero_lt_one.trans hBJ)
    have hK : 2 + ((n : ℝ) - 2) * log (2 * π) ≤ B J := (le_max_right _ _).trans hB
    have hlogpos := log_pos (show 1 < 2 * π by linarith [pi_gt_three])
    unfold logLength
    rw [log_one, sub_zero, mul_one]
    have hd : 0 < (n : ℝ) - 2 := by linarith
    apply (lt_div_iff₀ hd).mpr
    rw [add_mul, div_mul_cancel₀ _ hd.ne']
    nlinarith [mul_nonneg (show 0 ≤ 2 * π - 2 by linarith [pi_gt_three])
      (show 0 ≤ B J - 1 by linarith),
      mul_nonneg (show 0 ≤ (n : ℝ) - 2 by linarith) hlogpos.le]
  have hb₁ := remaining_wave_ge_one hn hL hr (hrem J hwin.1) hlarge
  have hrs : r ≤ (L : ℝ) ^ J := by
    refine (le_mul_of_one_le_right (by linarith [hr.1])
      (one_le_rpow hb₁ (by norm_num : 0 ≤ (1 / 3 : ℝ)))).trans ?_
    unfold J mobWaveBoxLevel
    rw [← rpow_natCast]
    exact (logb_le_iff_le_rpow hL' (mul_pos (zero_lt_one.trans_le hr.1)
      (rpow_pos_of_pos (zero_lt_one.trans_le hb₁) _))).mp (Nat.le_ceil _)
  have hrN := hrs.trans (pow_le_pow_right₀ hL'.le hwin.1)
  let j := ⌊logb L r⌋₊
  have hjr : (L : ℝ) ^ j ≤ r := by
    rw [← rpow_natCast]
    exact (le_logb_iff_rpow_le hL' (zero_lt_one.trans_le hr.1)).mp
      (Nat.floor_le (logb_nonneg hL' hr.1))
  have hjJ : j ≤ J := (pow_le_pow_iff_right₀ hL').mp (hjr.trans hrs)
  have hanti (l : ℕ) (hl : l ≤ J) : B J ≤ B l :=
    SpinPredictionBounds.remaining_anti hn hL (hrem l (hl.trans hwin.1))
      (hrem J hwin.1) hl
  obtain ⟨b', hb', hbounds⟩ := hsc β r B hβ hr.1 hrN hrem
    ((le_max_left _ _).trans (hB.trans (hanti j hjJ))) R hR
  have he := isRemaining_unique hn hb' hr
  subst b'
  obtain ⟨_, _, _, _, _, _, _, _, hdiff, _, _, hi, hk, _⟩ := hbounds
  change |B J - b| + |B k - B J| + |B j - B J| ≤ _ at hdiff
  have hlog := log_le_sub_one_of_pos (zero_lt_one.trans hBJ)
  have hcomp : B k - B J ≤ C * B J := by
    have h := mul_le_mul_of_nonneg_left (show 1 + log (B J) ≤ B J by linarith) hC.le
    linarith [abs_nonneg (B J - b), le_abs_self (B k - B J), abs_nonneg (B j - B J)]
  refine ⟨hanti, by linarith, ?_, ?_⟩
  · by_cases hi₀ : i = 0
    · exact Or.inl hi₀
    · exact Or.inr (hi (Nat.pos_of_ne_zero hi₀))
  · by_cases hk₀ : k = 0
    · exact Or.inl hk₀
    · exact Or.inr (hk (Nat.pos_of_ne_zero hk₀))

/-- Earlier boxes inherit the margin of the wave box if the stiffness is sufficiently large. -/
theorem trial_window_down {n L N J R l : ℕ} (hn : 3 ≤ n) (hL : 2 ≤ L)
    {β Pper : ℝ} {B : ℕ → ℝ}
    (hB : ∀ q ≤ N, IsRemaining n β ((L : ℝ) ^ q) (B q))
    (hJ : MobRectWindow L N J R R (B J) Pper) (hl : l ≤ J)
    (hlarge : 1 ≤ B J) (hP : 0 ≤ Pper)
    (hgap : 2 * stiffGamma n L * Pper ≤ B J * log L) :
    MobRectWindow L N l R R (B l) Pper := by
  have hs : L ^ l ≤ L ^ J := Nat.pow_le_pow_right (by omega) hl
  exact ⟨hl.trans hJ.1, hJ.2.1, hJ.2.2.1,
    (Nat.mul_le_mul_left 2 hs).trans hJ.2.2.2.1, hs.trans hJ.2.2.2.2.1,
    SpinPredictionBounds.margin_down hn hL (hB l (hl.trans hJ.1)) (hB J hJ.1)
      hl hlarge hP hgap hJ.2.2.2.2.2⟩

theorem mobAmplitude_pos {n : ℕ} {β B : ℝ} (hβ : 0 < β) (hB : 0 < B) :
    0 < mobAmplitude n β B := Real.rpow_pos_of_pos (div_pos hB hβ) _

/-- The normalization of the local value error at L5531. -/
theorem value_scale {n : ℕ} (hn : 3 ≤ n) {β r B B' K : ℝ}
    (hβ : 0 < β) (hr : 0 < r) (hB : 0 < B) (hK : 1 ≤ K)
    (hB' : B ≤ B') (hcomp : B' ≤ K * B) :
    sqrt ((β / r ^ 2) / mobilityScale n β B) * mobAmplitude n β B' ≤
      K * sqrt B / r := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : 0 < (n : ℝ) - 2 := by linarith
  have hκ : 0 < ((n : ℝ) - 2)⁻¹ := inv_pos.mpr hd
  have hκ₁ : ((n : ℝ) - 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hν : spinNu n 1 = (1 + ((n : ℝ) - 2)⁻¹) / 2 := by
    unfold spinNu harmonicExponent
    push_cast
    field_simp
    ring
  have hν₁ : spinNu n 1 ≤ 1 := by linarith
  have hν₀ : 0 ≤ spinNu n 1 := by linarith
  have hratio : mobAmplitude n β B' ≤ K * mobAmplitude n β B := by
    unfold mobAmplitude spinAmplitude
    calc
      _ ≤ (K * (B / β)) ^ spinNu n 1 := by
        apply rpow_le_rpow (div_nonneg (hB.le.trans hB') hβ.le) _ hν₀
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right hcomp hβ.le
      _ = K ^ spinNu n 1 * (B / β) ^ spinNu n 1 :=
        mul_rpow (by linarith) (by positivity)
      _ ≤ K * (B / β) ^ spinNu n 1 := by
        gcongr
        simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hK hν₁
  have hs : mobAmplitude n β B ^ 2 = (B / β) * mobilityScale n β B := by
    unfold mobAmplitude spinAmplitude mobilityScale
    rw [← rpow_natCast, ← rpow_mul (by positivity), hν]
    norm_num
    rw [rpow_add (by positivity), rpow_one]
  have hθ : 0 < mobilityScale n β B := rpow_pos_of_pos (div_pos hB hβ) _
  have he : sqrt ((β / r ^ 2) / mobilityScale n β B) * mobAmplitude n β B =
      sqrt B / r := by
    apply (sq_eq_sq₀ (mul_nonneg (sqrt_nonneg _) (mobAmplitude_pos hβ hB).le)
      (by positivity)).mp
    rw [mul_pow, sq_sqrt (by positivity), hs, div_pow, sq_sqrt hB.le]
    field_simp
  calc
    _ ≤ sqrt ((β / r ^ 2) / mobilityScale n β B) *
        (K * mobAmplitude n β B) := mul_le_mul_of_nonneg_left hratio (sqrt_nonneg _)
    _ = K * (sqrt B / r) := by rw [← he]; ring
    _ = _ := by ring

end SigmaModel.MobTrialValueTools
