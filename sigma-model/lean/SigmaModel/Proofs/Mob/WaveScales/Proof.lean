module

public import SigmaModel.Proofs.Mob.WaveScales.Box

/-! MobWaveScales, the wave scales and radial gap (L5485–L5496, L5566–L5576). -/

public section

open Real

namespace SigmaModel.MobWaveScaleBounds

private theorem fine_levels {L : ℕ} (hL : 1 < (L : ℝ)) {r b D : ℝ}
    (hr : 1 ≤ r) (hb : 1 ≤ b) (hD : 0 ≤ D) :
    let j := ⌊logb L r⌋₊
    let i := mobWaveMiddleLevel L r b
    let k := mobWaveFineLevel L i b D
    k ≤ i ∧ i ≤ j ∧
      log r - (2 + D) * log b - 2 * log L ≤ (k : ℝ) * log L ∧
      (0 < i → (L : ℝ) ^ i ≤ r / b ^ 2) ∧
      (0 < k → D * log b ≤ ((i - k : ℕ) : ℝ) * log L) := by
  intro j i k
  have hl := log_pos hL
  have hr₀ := zero_lt_one.trans_le hr
  have hb₀ := zero_lt_one.trans_le hb
  have hlogb := log_nonneg hb
  have hmid : logb L (r * b ^ (-2 : ℝ)) = (log r - 2 * log b) / log L := by
    rw [logb, log_mul hr₀.ne' (rpow_pos_of_pos hb₀ _).ne', log_rpow hb₀]
    ring
  have hfine : logb L ((L : ℝ) ^ i * b ^ (-D)) =
      ((i : ℝ) * log L - D * log b) / log L := by
    rw [logb, log_mul (pow_ne_zero _ (by positivity)) (rpow_pos_of_pos hb₀ _).ne',
      log_pow, log_rpow hb₀]
    ring
  have hij : i ≤ j := by
    change ⌊logb L (r * b ^ (-2 : ℝ))⌋₊ ≤ ⌊logb L r⌋₊
    apply Nat.floor_mono
    rw [hmid]
    change _ ≤ log r / log L
    exact div_le_div_of_nonneg_right (by linarith) hl.le
  have hki : k ≤ i := by
    change ⌊logb L ((L : ℝ) ^ i * b ^ (-D))⌋₊ ≤ i
    rw [hfine]
    have h : ((i : ℝ) * log L - D * log b) / log L ≤ (i : ℝ) :=
      (div_le_iff₀ hl).mpr (by linarith [mul_nonneg hD hlogb])
    simpa using Nat.floor_mono h
  have hmidlo : log r - 2 * log b < ((i : ℝ) + 1) * log L := by
    have h := Nat.lt_floor_add_one (logb L (r * b ^ (-2 : ℝ)))
    change logb L (r * b ^ (-2 : ℝ)) < (i : ℝ) + 1 at h
    rwa [hmid, div_lt_iff₀ hl] at h
  have hfinelo : (i : ℝ) * log L - D * log b < ((k : ℝ) + 1) * log L := by
    have h := Nat.lt_floor_add_one (logb L ((L : ℝ) ^ i * b ^ (-D)))
    change logb L ((L : ℝ) ^ i * b ^ (-D)) < (k : ℝ) + 1 at h
    rwa [hfine, div_lt_iff₀ hl] at h
  refine ⟨hki, hij, by linarith only [hmidlo, hfinelo], ?_, ?_⟩
  · intro hi
    have hi' : 1 ≤ logb L (r * b ^ (-2 : ℝ)) := Nat.floor_pos.mp hi
    have hf : (i : ℝ) ≤ logb L (r * b ^ (-2 : ℝ)) :=
      Nat.floor_le (zero_le_one.trans hi')
    rw [hmid, le_div_iff₀ hl] at hf
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_pow, log_div hr₀.ne' (pow_ne_zero _ hb₀.ne'), log_pow]
    push_cast
    linarith only [hf]
  · intro hk
    have hk' : 1 ≤ logb L ((L : ℝ) ^ i * b ^ (-D)) := Nat.floor_pos.mp hk
    have hf : (k : ℝ) ≤ logb L ((L : ℝ) ^ i * b ^ (-D)) :=
      Nat.floor_le (zero_le_one.trans hk')
    rw [hfine, le_div_iff₀ hl] at hf
    rw [Nat.cast_sub hki]
    linarith only [hf]

private theorem box_ratios {L J : ℕ} (hL : 1 < (L : ℝ)) {r Br b : ℝ}
    (hr : 1 ≤ r) (hb : 1 ≤ b) (hbr : b ≤ Br) (hcomp : Br ≤ 2 * b)
    (hlo : log r + log Br / 3 ≤ (J : ℝ) * log L)
    (hhi : (J : ℝ) * log L < log r + log Br / 3 + log L) :
    r / (L : ℝ) ^ J ≤ mobEpsilon b ∧
      (L : ℝ) ^ J / r ≤ (2 * L) / mobEpsilon b := by
  have hr₀ := zero_lt_one.trans_le hr
  have hb₀ := zero_lt_one.trans_le hb
  have hBr₀ := hb₀.trans_le hbr
  have hL₀ : 0 < (L : ℝ) := by linarith
  have hs₀ := pow_pos hL₀ J
  have hBrpow := rpow_pos_of_pos hBr₀ (1 / 3 : ℝ)
  have hbpow := rpow_pos_of_pos hb₀ (1 / 3 : ℝ)
  have hslo : r * Br ^ (1 / 3 : ℝ) ≤ (L : ℝ) ^ J := by
    apply (log_le_log_iff (mul_pos hr₀ hBrpow) hs₀).mp
    rw [log_mul hr₀.ne' hBrpow.ne', log_rpow hBr₀, log_pow]
    linarith only [hlo]
  have hshi : (L : ℝ) ^ J ≤ (L : ℝ) * r * Br ^ (1 / 3 : ℝ) := by
    apply (log_le_log_iff hs₀ (by positivity)).mp
    rw [log_pow, log_mul (mul_pos hL₀ hr₀).ne' hBrpow.ne',
      log_mul hL₀.ne' hr₀.ne', log_rpow hBr₀]
    linarith only [hhi]
  have hroot : b ^ (1 / 3 : ℝ) ≤ Br ^ (1 / 3 : ℝ) :=
    rpow_le_rpow hb₀.le hbr (by norm_num)
  have htwo : (2 : ℝ) ^ (1 / 3 : ℝ) ≤ 2 := by
    simpa only [rpow_one] using
      rpow_le_rpow_of_exponent_le (show 1 ≤ (2 : ℝ) by norm_num)
        (show (1 / 3 : ℝ) ≤ 1 by norm_num)
  have hroot' : Br ^ (1 / 3 : ℝ) ≤ 2 * b ^ (1 / 3 : ℝ) := by
    calc
      _ ≤ (2 * b) ^ (1 / 3 : ℝ) := rpow_le_rpow hBr₀.le hcomp (by norm_num)
      _ = (2 : ℝ) ^ (1 / 3 : ℝ) * b ^ (1 / 3 : ℝ) := by
        rw [mul_rpow (by norm_num) hb₀.le]
      _ ≤ _ := mul_le_mul_of_nonneg_right htwo hbpow.le
  rw [mobEpsilon, rpow_neg hb₀.le]
  constructor
  · calc
      _ ≤ r / (r * b ^ (1 / 3 : ℝ)) :=
        div_le_div_of_nonneg_left hr₀.le (mul_pos hr₀ hbpow)
          ((mul_le_mul_of_nonneg_left hroot hr₀.le).trans hslo)
      _ = _ := by field_simp
  · rw [div_inv_eq_mul, div_le_iff₀ hr₀]
    exact hshi.trans (by
      calc
        _ ≤ (L : ℝ) * r * (2 * b ^ (1 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_left hroot' (by positivity)
        _ = _ := by ring)

private theorem mobility_diff {n : ℕ} (hn : 3 ≤ n) {β b b' K : ℝ}
    (hβ : 0 < β) (hb : 1 ≤ b) (hbb : b ≤ b') (hK : 0 ≤ K)
    (hgap : b' - b ≤ K * (1 + log b)) :
    |mobilityScale n β b / mobilityScale n β b' - 1| ≤ 3 * K * mobEpsilon b := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hden : 1 ≤ (n : ℝ) - 2 := by linarith
  have hκ : 0 ≤ ((n : ℝ) - 2)⁻¹ := by positivity
  have hκ' : ((n : ℝ) - 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hden
  have hb₀ := zero_lt_one.trans_le hb
  have hb' := hb₀.trans_le hbb
  have he : mobilityScale n β b / mobilityScale n β b' =
      (b / b') ^ (((n : ℝ) - 2)⁻¹) := by
    unfold mobilityScale
    rw [← div_rpow (by positivity) (by positivity)]
    congr 1
    field_simp
  rw [he]
  have hx : b / b' ≤ 1 := (div_le_one hb').2 hbb
  have hx₀ : 0 < b / b' := by positivity
  have hlo : b / b' ≤ (b / b') ^ (((n : ℝ) - 2)⁻¹) := by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_ge hx₀ hx hκ'
  have hhi := rpow_le_one hx₀.le hx hκ
  have hlog := log_le_rpow_div (ε := 2 / 3) hb₀.le (by norm_num)
  have hp := one_le_rpow hb (by norm_num : 0 ≤ (2 / 3 : ℝ))
  have hpow : b ^ (2 / 3 : ℝ) = mobEpsilon b * b := by
    rw [mobEpsilon, ← rpow_add_one hb₀.ne']
    congr 1
    norm_num
  have hlog' : 1 + log b ≤ 3 * (mobEpsilon b * b) := by
    rw [← hpow]
    linarith only [hp, hlog]
  rw [abs_of_nonpos (sub_nonpos.mpr hhi)]
  calc
    _ ≤ (b' - b) / b' := by rw [sub_div, div_self hb'.ne']; linarith
    _ ≤ (b' - b) / b := div_le_div_of_nonneg_left (sub_nonneg.mpr hbb) hb₀ hbb
    _ ≤ K * (1 + log b) / b := div_le_div_of_nonneg_right hgap hb₀.le
    _ ≤ _ := by
      apply (div_le_iff₀ hb₀).mpr
      nlinarith only [mul_le_mul_of_nonneg_left hlog' hK]

private theorem remaining_fine_bound {n L J k : ℕ} (hn : 3 ≤ n)
    (hL : 1 < (L : ℝ)) {β r Br b bk D : ℝ} (hb : 2 ≤ b) (hbr : b ≤ Br)
    (hcomp : Br ≤ 2 * b) (hkJ : k ≤ J)
    (hB : IsRemaining n β ((L : ℝ) ^ J) b)
    (hBk : IsRemaining n β ((L : ℝ) ^ k) bk) (hD : 0 ≤ D)
    (hJhi : (J : ℝ) * log L < log r + log Br / 3 + log L)
    (hklo : log r - (2 + D) * log b - 2 * log L ≤ (k : ℝ) * log L) :
    bk - b ≤ ((n : ℝ) - 2) * (3 * log L + D + 3) * (1 + log b) := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hl := log_pos hL
  have hb₀ : 0 < b := by linarith
  have hBr₀ := hb₀.trans_le hbr
  have hBrsq : Br ≤ b ^ 2 := hcomp.trans (by nlinarith)
  have hlog := log_le_log hBr₀ hBrsq
  rw [log_pow] at hlog
  norm_num at hlog
  have hs₀ : 0 < (L : ℝ) ^ J := by positivity
  have hk₀ : 0 < (L : ℝ) ^ k := by positivity
  have hdiff := (LocPressureNodes.remaining_change hn hB hBk (by linarith)
    (pow_le_pow_right₀ hL.le hkJ)).2
  rw [log_div hs₀.ne' hk₀.ne', log_pow, log_pow] at hdiff
  have hspan : (J : ℝ) * log L - (k : ℝ) * log L ≤
      (3 * log L + D + 3) * (1 + log b) := by
    nlinarith only [hJhi, hklo, hlog, hl, hD, log_nonneg (by linarith : 1 ≤ b),
      mul_nonneg hl.le (log_nonneg (by linarith : 1 ≤ b))]
  exact hdiff.trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hspan (by linarith))

end SigmaModel.MobWaveScaleBounds

namespace SigmaModel

open MobWaveScaleBounds

theorem MobWaveScales.proof : MobWaveScales.Stmt := by
  intro n L hn hL H hH m hm Cgap hgap D₂ hD Pper hP
  have hL' : 1 < (L : ℝ) := by exact_mod_cast (show 1 < L by omega)
  have hL₂ : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hl := log_pos hL'
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hDpos : 0 < D₂ := (mul_pos (by positivity) hl).trans hD
  let K := ((n : ℝ) - 2) * (3 * log L + D₂ + 3)
  have hK : 0 < K := mul_pos (by linarith) (by linarith)
  let C := 1 + 2 * (L : ℝ) + 3 * K
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨Tmargin, hTm, hmargin⟩ :=
    LocFullPeriodMargin.proof n L hn hL H hH m hm Pper hP
  obtain ⟨T, hT, hbox⟩ := choose_box hn hL hH hm (max Tmargin (1 + K))
  refine ⟨C, T, hC, hT, ?_⟩
  intro β r B N j hβ hr hrN hrem hlarge R hfull
  obtain ⟨Br, hBr, hjJ, hJN, hMb, hb, hbr, hBrj, hcomp, hJlo, hJhi⟩ :=
    hbox β r B hβ hr hrN hrem hlarge R hfull
  let J := mobWaveBoxLevel L r Br
  let b := B J
  let s := (L : ℝ) ^ J
  let i := mobWaveMiddleLevel L r b
  let k := mobWaveFineLevel L i b D₂
  have hb₀ : 0 < b := by linarith
  have hb₁ : 1 ≤ b := by linarith
  have hBr₀ := hb₀.trans_le hbr
  have hr₀ := zero_lt_one.trans_le hr
  have hs₀ : 0 < s := by dsimp [s]; positivity
  obtain ⟨hki, hij, hklo, hmid, hfine⟩ := fine_levels hL' hr hb₁ hDpos.le
  have hkJ : k ≤ J := hki.trans (hij.trans hjJ)
  have hjN := hjJ.trans hJN.le
  have hkN := hkJ.trans hJN.le
  have hrs : r ≤ s := by
    apply (log_le_log_iff hr₀ hs₀).mp
    change log r ≤ log ((L : ℝ) ^ J)
    rw [log_pow]
    linarith only [hJlo, log_nonneg (hb₁.trans hbr)]
  have hrest : s * (L : ℝ) ≤ (L : ℝ) ^ N := by
    dsimp [s]
    rw [← pow_succ]
    exact pow_le_pow_right₀ hL'.le (by omega)
  have htwor : 2 * r ≤ (L : ℝ) ^ N := calc
    _ ≤ s * (L : ℝ) := by nlinarith only [mul_le_mul_of_nonneg_left hrs (by norm_num : 0 ≤ (2 : ℝ)),
      mul_le_mul_of_nonneg_left hL₂ hs₀.le]
    _ ≤ _ := hrest
  have hRpos : 0 < R := by have := hfull.1; omega
  have hR : L ^ N ≤ R := Nat.le_of_dvd hRpos
    ((dvd_mul_left _ _).trans hfull.2.2)
  have htwos : 2 * L ^ J ≤ R := calc
    _ ≤ L ^ (J + 1) := by
      rw [pow_succ, Nat.mul_comm 2]
      exact Nat.mul_le_mul_left _ hL
    _ ≤ L ^ N := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ R := hR
  have hmarg : LocMargin L N J R R b Pper :=
    ⟨N, hmargin β hβ J hJN.le b (hrem J hJN.le)
      ((le_max_left _ _).trans hMb) R R hfull hfull⟩
  have hdiff : B k - b ≤ K * (1 + log b) :=
    remaining_fine_bound hn hL' hb hbr (hBrj.trans hcomp) hkJ
      (hrem J hJN.le) (hrem k hkN) hDpos.le hJhi hklo
  have hbj : b ≤ B j := hbr.trans hBrj
  have hjk : B j ≤ B k := (LocPressureNodes.remaining_change hn (hrem j hjN)
    (hrem k hkN) (hb₁.trans hbj) (pow_le_pow_right₀ hL'.le (hki.trans hij))).1
  have hdiffj : B j - b ≤ K * (1 + log b) := by linarith only [hjk, hdiff]
  have hsum : |b - Br| + |B k - b| + |B j - b| ≤ C * (1 + log b) := by
    rw [abs_of_nonpos (sub_nonpos.mpr hbr),
      abs_of_nonneg (sub_nonneg.mpr (hbj.trans hjk)), abs_of_nonneg (sub_nonneg.mpr hbj)]
    have hCK : 3 * K ≤ C := by dsimp [C]; linarith
    nlinarith only [hbr, hBrj, hjk, hdiff,
      mul_le_mul_of_nonneg_right hCK (by linarith [log_nonneg hb₁] : 0 ≤ 1 + log b)]
  obtain ⟨hratio, hsratio⟩ := box_ratios hL' hr hb₁ hbr (hBrj.trans hcomp) hJlo hJhi
  have hε : 0 < mobEpsilon b := rpow_pos_of_pos hb₀ _
  have hC₁ : 1 ≤ C := by dsimp [C]; linarith
  have hC₂ : 2 * (L : ℝ) ≤ C := by dsimp [C]; linarith
  have hC₃ : 3 * K ≤ C := by dsimp [C]; linarith
  have hgapfine : 0 < k → Cgap * log (B k) ≤ ((i - k : ℕ) : ℝ) := by
    intro hk
    have hbK : 1 + K ≤ b := (le_max_right _ _).trans hMb
    have hlog := log_le_sub_one_of_pos hb₀
    have hBk : B k ≤ b ^ 2 := by
      nlinarith only [hdiff, mul_le_mul_of_nonneg_left hlog hK.le,
        mul_le_mul_of_nonneg_right hbK hb₀.le]
    have hlogk := log_le_log (hb₀.trans_le (hbj.trans hjk)) hBk
    rw [log_pow] at hlogk
    norm_num at hlogk
    have h := hfine hk
    apply le_of_mul_le_mul_right _ hl
    calc
      Cgap * log (B k) * log L ≤ (2 * Cgap * log L) * log b := by
        nlinarith only [mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hlogk hgap.le) hl.le]
      _ ≤ D₂ * log b := mul_le_mul_of_nonneg_right hD.le (log_nonneg hb₁)
      _ ≤ _ := h
  have hmob := mobility_diff hn (by linarith : 0 < β) hb₁ hbj hK.le hdiffj
  exact ⟨Br, hBr, hki, hij, hjJ, hJN.le, by linarith, htwor, htwos, hmarg, hsum,
    hratio.trans (by simpa using mul_le_mul_of_nonneg_right hC₁ hε.le),
    hsratio.trans (div_le_div_of_nonneg_right hC₂ hε.le), hmid, hgapfine,
    hmob.trans (mul_le_mul_of_nonneg_right hC₃ hε.le)⟩

end SigmaModel
