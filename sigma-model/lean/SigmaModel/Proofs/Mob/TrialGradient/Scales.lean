module

public import SigmaModel.Statements.Mob.Trials
public import SigmaModel.Proofs.Spin.Prediction.Scales
public import SigmaModel.Proofs.Excess.Slope.Grid

/-! Scale comparisons for l.mob.trials/ii at L5485–L5496, L5533. -/

public section

open Real Filter

namespace SigmaModel.MobTrialGradientProof

theorem wave_scale_comparison (hw : MobWaveScales.Stmt) {n L m : ℕ}
    (hn : 3 ≤ n) (hL : 2 ≤ L) {H gap D₂ : ℝ} (hH : 2 ≤ H) (hm : 1 ≤ m)
    (hg : 0 < gap) (hD : 2 * gap * log L < D₂) :
    ∃ C B₀ : ℝ, 0 < C ∧ 1 < B₀ ∧
      ∀ {β r Bᵣ Pper : ℝ} {B : ℕ → ℝ} {R J i k : ℕ},
      H ≤ β → (∀ v ≤ gridTop n L H β, IsRemaining n β ((L : ℝ)^v) (B v)) →
      MobTrialWindow n L m H β r D₂ Bᵣ Pper B R J i k → B₀ ≤ B J →
      |B k - B J| ≤ C * (1 + log (B J)) ∧
      (k = 0 ∨ gap * log (B k) ≤ (i-k : ℕ)) ∧
      (k = 0 ∨ (L : ℝ)^k ≤ r / (B J)^2) := by
  obtain ⟨C, Bmin, hC, hBmin, hw⟩ := hw n L hn hL H hH m hm gap hg D₂ hD 1 zero_lt_one
  have hlim := (tendsto_logLength hn).eventually_ge_atTop
    (logLength n 1 + log (2*π)/3 + 1)
  obtain ⟨b₀, hb₀⟩ := eventually_atTop.mp hlim
  refine ⟨C, max b₀ Bmin, hC, hBmin.trans_le (le_max_right _ _), ?_⟩
  intro β r Bᵣ Pper B R J i k hβ hrem hw' hB
  obtain ⟨hfull, hr, hBJ, hD', rfl, rfl, rfl, hki, hiJ, hrect⟩ := hw'
  let J := mobWaveBoxLevel L r Bᵣ
  let i := mobWaveMiddleLevel L r (B J)
  let k := mobWaveFineLevel L i (B J) D₂
  have hJ : J ≤ gridTop n L H β := hrect.1
  have hL' : 1 < (L : ℝ) := by exact_mod_cast (show 1 < L by omega)
  have hr₀ : 0 < r := zero_lt_one.trans_le hr.1
  have hb : 0 < Bᵣ := (inv_pos.mpr (by positivity : 0 < 2 * π)).trans_le hr.2.2.1
  have hlow : r * Bᵣ ^ (1/3 : ℝ) ≤ (L : ℝ)^J := by
    rw [← rpow_natCast]
    exact (logb_le_iff_le_rpow hL' (by positivity)).mp (Nat.le_ceil _)
  have hBr : 1 ≤ Bᵣ := by
    by_contra! hlt
    have hl := log_le_log (mul_pos hr₀ (rpow_pos_of_pos hb _)) hlow
    rw [log_mul hr₀.ne' (rpow_pos_of_pos hb _).ne', log_rpow hb] at hl
    have hlb := log_le_log (inv_pos.mpr (by positivity : 0 < 2 * π)) hr.2.2.1
    rw [log_inv] at hlb
    have hm := (logLength_strictMonoOn hn).monotoneOn hr.2.2.1
      (show (2 * π)⁻¹ ≤ (1 : ℝ) by
        apply inv_le_one_of_one_le₀
        linarith [pi_gt_three]) hlt.le
    have hlarge := hb₀ (B J) ((le_max_left _ _).trans hB)
    have hstab := (hrem J hJ).2.2.2
    rw [hr.2.2.2] at hm
    rw [hstab] at hlarge
    linarith
  have hrs : r ≤ (L : ℝ)^J :=
    (le_mul_of_one_le_right hr₀.le (one_le_rpow hBr (by norm_num))).trans hlow
  have hrN := hrs.trans (pow_le_pow_right₀ hL'.le hJ)
  let j := ⌊logb L r⌋₊
  have hjr : (L : ℝ)^j ≤ r := by
    rw [← rpow_natCast]
    exact (le_logb_iff_rpow_le hL' hr₀).mp (Nat.floor_le (logb_nonneg hL' hr.1))
  have hjJ : j ≤ J := (pow_le_pow_iff_right₀ hL').mp (hjr.trans hrs)
  have hBj := SpinPredictionBounds.remaining_anti hn hL (hrem j (hjJ.trans hJ))
    (hrem J hJ) hjJ
  obtain ⟨b', hb', hbounds⟩ := hw β r B hβ hr.1 hrN hrem
    ((le_max_right _ _).trans (hB.trans hBj)) R hfull
  have he := isRemaining_unique hn hb' hr
  subst b'
  dsimp only at hbounds
  have hdiff := hbounds.2.2.2.2.2.2.2.2.1
  refine ⟨?_, ?_, ?_⟩
  · linarith [abs_nonneg (B J - Bᵣ), abs_nonneg (B j - B J)]
  · by_cases hk : k = 0
    · exact Or.inl hk
    · exact Or.inr (hbounds.2.2.2.2.2.2.2.2.2.2.2.2.1 (Nat.pos_of_ne_zero hk))
  · by_cases hk : k = 0
    · exact Or.inl hk
    · have hi : 0 < i := (Nat.pos_of_ne_zero hk).trans_le hki
      exact Or.inr ((pow_le_pow_right₀ hL'.le hki).trans
        (hbounds.2.2.2.2.2.2.2.2.2.2.2.1 hi))

theorem epsilon_bounds {b : ℝ} (hb : 1 ≤ b) :
    0 < mobEpsilon b ∧ mobEpsilon b ≤ 1 ∧ b⁻¹ ≤ mobEpsilon b ^ 2 ∧
      (1 + log b) / b ≤ 4 * mobEpsilon b ^ 2 := by
  have hb₀ : 0 < b := zero_lt_one.trans_le hb
  have hε : 0 < mobEpsilon b := rpow_pos_of_pos hb₀ _
  have he : mobEpsilon b ^ 2 = b ^ (-(2/3 : ℝ)) := by
    rw [mobEpsilon, ← rpow_natCast, ← rpow_mul hb₀.le]
    norm_num
  refine ⟨hε, ?_, ?_, ?_⟩
  · unfold mobEpsilon
    exact rpow_le_one_of_one_le_of_nonpos hb (by norm_num)
  · rw [he, ← rpow_neg_one]
    exact rpow_le_rpow_of_exponent_le hb (by norm_num)
  · rw [he, div_le_iff₀ hb₀, mul_assoc, ← rpow_add_one hb₀.ne']
    have hlog := log_le_rpow_div (ε := 1/3) hb₀.le (by norm_num)
    have hp := one_le_rpow hb (show 0 ≤ (1/3 : ℝ) by norm_num)
    norm_num at hlog ⊢
    linarith

theorem amplitude_exponent {n : ℕ} (hn : 3 ≤ n) :
    0 ≤ spinNu n 1 ∧ spinNu n 1 ≤ 1 ∧
      2 * spinNu n 1 - 1 = ((n : ℝ)-2)⁻¹ := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hden : 0 < (n : ℝ)-2 := by linarith
  unfold spinNu harmonicExponent
  norm_num
  refine ⟨div_nonneg (div_nonneg (by linarith) hden.le) (by norm_num), ?_, ?_⟩
  · rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2), div_le_iff₀ hden]
    linarith
  · field_simp
    ring

theorem amplitude_ratio {n : ℕ} (hn : 3 ≤ n) {β b b' C : ℝ}
    (hβ : 0 < β) (hb : 1 ≤ b) (hbb : b ≤ b') (hC : 0 ≤ C)
    (hgap : b' - b ≤ C * (1 + log b)) :
    let u := mobAmplitude n β b / mobAmplitude n β b'
    0 < u ∧ u ≤ 1 ∧ |u-1| ≤ 4*C*mobEpsilon b^2 := by
  dsimp only
  have hb₀ : 0 < b := zero_lt_one.trans_le hb
  have hb' : 0 < b' := hb₀.trans_le hbb
  have hν := amplitude_exponent hn
  have he : mobAmplitude n β b / mobAmplitude n β b' = (b/b') ^ spinNu n 1 := by
    unfold mobAmplitude spinAmplitude
    rw [← div_rpow (by positivity) (by positivity)]
    congr 1
    field_simp
  rw [he]
  have hx : b/b' ≤ 1 := (div_le_one hb').2 hbb
  have hx₀ : 0 < b/b' := by positivity
  have hlow : b/b' ≤ (b/b') ^ spinNu n 1 := by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_ge hx₀ hx hν.2.1
  have hhigh := rpow_le_one hx₀.le hx hν.1
  refine ⟨rpow_pos_of_pos hx₀ _, hhigh, ?_⟩
  rw [abs_of_nonpos (by linarith : (b/b') ^ spinNu n 1 - 1 ≤ 0)]
  have h := (epsilon_bounds hb).2.2.2
  calc
    _ ≤ (b'-b)/b' := by rw [sub_div, div_self hb'.ne']; linarith
    _ ≤ (b'-b)/b := div_le_div_of_nonneg_left (sub_nonneg.mpr hbb) hb₀ hbb
    _ ≤ C * ((1 + log b)/b) := by rw [← mul_div_assoc]; gcongr
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left h hC]

theorem normalized_scale {n : ℕ} (hn : 3 ≤ n) {β b b' C Ca α : ℝ}
    (hβ : 0 < β) (hb : 1 ≤ b) (hbb : b ≤ b') (hC : 0 ≤ C)
    (hgap : b' - b ≤ C * (1 + log b)) (hCa : 0 ≤ Ca)
    (hα : |α - 1| ≤ Ca / b') (hlarge : 2*Ca ≤ b) :
    let lam := (mobAmplitude n β b'/α)^2 / ((b'/β) * mobilityScale n β b)
    0 < α ∧ 0 ≤ lam ∧ |lam-1| ≤ (16*C+10*Ca)*mobEpsilon b^2 := by
  dsimp only
  have hb₀ : 0 < b := zero_lt_one.trans_le hb
  have hb' : 0 < b' := hb₀.trans_le hbb
  have hν := amplitude_exponent hn
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hκ : 0 ≤ ((n : ℝ)-2)⁻¹ ∧ ((n : ℝ)-2)⁻¹ ≤ 1 :=
    ⟨inv_nonneg.mpr (by linarith), inv_le_one_of_one_le₀ (by linarith)⟩
  have hsmall : |α-1| ≤ 1/2 :=
    hα.trans ((div_le_iff₀ hb').2 (by linarith))
  obtain ⟨hlo, hhi⟩ := abs_le.mp hsmall
  have hα₀ : 0 < α := by linarith
  have he : (mobAmplitude n β b'/α)^2 / ((b'/β) * mobilityScale n β b) =
      (b'/b)^(((n : ℝ)-2)⁻¹) / α^2 := by
    unfold mobAmplitude spinAmplitude mobilityScale
    rw [div_pow, ← rpow_natCast, ← rpow_mul (by positivity : 0 ≤ b'/β)]
    norm_num
    rw [div_div, mul_comm (spinNu n 1) 2]
    have hpower : 2 * spinNu n 1 = 1 + ((n : ℝ)-2)⁻¹ := by linarith [hν.2.2]
    rw [hpower, rpow_add (by positivity : 0 < b'/β), rpow_one,
      div_rpow hb'.le hb₀.le]
    have h1 := div_rpow hb'.le hβ.le (((n : ℝ)-2)⁻¹)
    have h2 := div_rpow hb₀.le hβ.le (((n : ℝ)-2)⁻¹)
    rw [h1, h2]
    field_simp
  rw [he]
  have hx : 1 ≤ b'/b := (one_le_div hb₀).2 hbb
  have hpow₁ := one_le_rpow hx hκ.1
  have hpow₂ : (b'/b)^(((n : ℝ)-2)⁻¹) ≤ b'/b := by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hx hκ.2
  have hε := epsilon_bounds hb
  have hδ : (b'/b)^(((n : ℝ)-2)⁻¹) - 1 ≤ 4*C*mobEpsilon b^2 := by
    calc
      _ ≤ (b'-b)/b := by rw [sub_div, div_self hb₀.ne']; linarith
      _ ≤ C*((1+log b)/b) := by rw [← mul_div_assoc]; gcongr
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hε.2.2.2 hC]
  have hαerr : |α-1| ≤ Ca * mobEpsilon b^2 := by
    apply hα.trans
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left ((inv_anti₀ hb₀ hbb).trans hε.2.2.1) hCa
  have hαsq : |α^2-1| ≤ (5/2)*Ca*mobEpsilon b^2 := by
    rw [show α^2-1 = (α-1)*(α+1) by ring, abs_mul, abs_of_nonneg (by linarith : 0 ≤ α+1)]
    have := mul_le_mul hαerr (show α+1 ≤ 5/2 by linarith) (by positivity) (by positivity)
    nlinarith
  refine ⟨hα₀, by positivity, ?_⟩
  rw [show (b'/b)^(((n : ℝ)-2)⁻¹) / α^2 - 1 =
    ((b'/b)^(((n : ℝ)-2)⁻¹) - α^2) / α^2 by
      field_simp, abs_div, abs_of_nonneg (sq_nonneg α)]
  apply (div_le_iff₀ (sq_pos_of_pos hα₀)).2
  have ht := abs_sub_le ((b'/b)^(((n : ℝ)-2)⁻¹)) 1 (α^2)
  rw [abs_of_nonneg (sub_nonneg.mpr hpow₁), abs_sub_comm 1] at ht
  have hl : 1/4 ≤ α^2 := by nlinarith
  have hh := mul_le_mul_of_nonneg_left hl
    (show 0 ≤ (16*C+10*Ca)*mobEpsilon b^2 by positivity)
  nlinarith

theorem finer_error_scales {b b' : ℝ} (hb : 1 ≤ b) (hbb : b ≤ b') :
    (b')⁻¹ ≤ mobEpsilon b ^ 2 ∧ (Real.sqrt b')⁻¹ ≤ mobEpsilon b ∧
      mobEpsilon b' ≤ mobEpsilon b := by
  have hb₀ : 0 < b := zero_lt_one.trans_le hb
  have hb' : 0 < b' := hb₀.trans_le hbb
  refine ⟨(inv_anti₀ hb₀ hbb).trans (epsilon_bounds hb).2.2.1, ?_, ?_⟩
  · rw [Real.sqrt_eq_rpow, ← rpow_neg hb'.le]
    unfold mobEpsilon
    exact (rpow_le_rpow_of_nonpos hb₀ hbb (by norm_num)).trans
      (rpow_le_rpow_of_exponent_le hb (by norm_num))
  · unfold mobEpsilon
    exact rpow_le_rpow_of_nonpos hb₀ hbb (by norm_num)

theorem smoothing_threshold {c b : ℝ} (hc : 0 < c) (hb : (6*c+1)^3 ≤ b) :
    3*c*mobEpsilon b < 1/2 := by
  have hbc : 0 < b := lt_of_lt_of_le (by positivity) hb
  have hpow := rpow_le_rpow (by positivity : 0 ≤ (6*c+1)^3) hb
    (by norm_num : 0 ≤ (1/3:ℝ))
  rw [← rpow_natCast, ← rpow_mul (by positivity : 0 ≤ 6*c+1)] at hpow
  norm_num at hpow
  rw [mobEpsilon, rpow_neg hbc.le, ← div_eq_mul_inv]
  apply (div_lt_iff₀ (rpow_pos_of_pos hbc _)).2
  linarith

theorem fine_profile_side {L k : ℕ} {r b : ℝ} (hr : 0 < r) (hb : 1 ≤ b)
    (hk : k = 0 ∨ (L : ℝ)^k ≤ r/b^2) :
    ((L^k-1 : ℕ):ℝ)/r ≤ mobEpsilon b := by
  rcases hk with rfl | hk
  · simp [le_of_lt (epsilon_bounds hb).1]
  · have h : ((L^k-1 : ℕ):ℝ) ≤ (L : ℝ)^k := by exact_mod_cast Nat.sub_le (L^k) 1
    have hb₀ : 0 < b := zero_lt_one.trans_le hb
    calc
      _ ≤ (L : ℝ)^k/r := div_le_div_of_nonneg_right h hr.le
      _ ≤ (r/b^2)/r := div_le_div_of_nonneg_right hk hr.le
      _ = b ^ (-2 : ℝ) := by rw [rpow_neg hb₀.le, rpow_two]; field_simp
      _ ≤ _ := rpow_le_rpow_of_exponent_le hb (by norm_num)

theorem fine_rect_window {n L N k J R : ℕ} (hn : 3 ≤ n) (hL : 2 ≤ L)
    {β : ℝ} {B : ℕ → ℝ} {Pper : ℝ} (hk : k ≤ J)
    (hj : MobRectWindow L N J R R (B J) Pper)
    (hB : ∀ l ≤ N, IsRemaining n β ((L : ℝ)^l) (B l))
    (hBJ : 1 ≤ B J) (hP : 0 ≤ Pper)
    (hlarge : 2*stiffGamma n L*Pper ≤ B J * Real.log L) :
    MobRectWindow L N k R R (B k) Pper := by
  have hpow : L^k ≤ L^J := Nat.pow_le_pow_right (by omega) hk
  refine ⟨hk.trans hj.1, hj.2.1, hj.2.2.1, ?_, ?_, ?_⟩
  · exact (Nat.mul_le_mul_left 2 hpow).trans hj.2.2.2.1
  · exact hpow.trans hj.2.2.2.2.1
  · exact SpinPredictionBounds.margin_down hn hL (hB k (hk.trans hj.1)) (hB J hj.1)
      hk hBJ hP hlarge hj.2.2.2.2.2

end SigmaModel.MobTrialGradientProof
