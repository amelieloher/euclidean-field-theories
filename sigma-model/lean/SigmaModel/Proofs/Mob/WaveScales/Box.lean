module

public import SigmaModel.Statements.Mob.Trials
public import SigmaModel.Proofs.Mob.WaveScales.Remaining
public import SigmaModel.Proofs.Model.Literal.GridRemaining
public import SigmaModel.Proofs.Loc.PrefixExtension.Margin
public import SigmaModel.Proofs.Loc.PressureNodes.Depth
import SigmaModel.Proofs.Loc.Score.Scales

/-! Box level and its stiffness in MobWaveScales (L5485–L5488). -/

public section

namespace SigmaModel.MobWaveScaleBounds

open Real Filter

private theorem remaining_inside_grid {n L : ℕ} (hn : 3 ≤ n) (hL : 2 ≤ L)
    {H β r : ℝ} (hH : 2 ≤ H) (hβ : H ≤ β) (hr : 1 ≤ r)
    (hrN : r ≤ (L : ℝ) ^ gridTop n L H β) :
    ∃ B, IsRemaining n β r B ∧ H ≤ B := by
  have hbase : (2 * π)⁻¹ ≤ H := by
    exact (inv_le_one_of_one_le₀ (by linarith [pi_gt_three])).trans (by linarith)
  obtain ⟨BN, hBN, hHN⟩ := GridRemaining.proof n hn L hL H β hbase hβ _ le_rfl
  obtain ⟨Br, hBr, hBNBr⟩ := remaining_at_shorter_length hn hBN hr hrN
  exact ⟨Br, hBr, hHN.trans hBNBr⟩

private theorem initial_level {L N : ℕ} (hL : 1 < (L : ℝ)) {r : ℝ}
    (hr : 1 ≤ r) (hrN : r ≤ (L : ℝ) ^ N) :
    let j := ⌊logb L r⌋₊
    j ≤ N ∧ (j : ℝ) * log L ≤ log r ∧ log r < ((j : ℝ) + 1) * log L := by
  dsimp only
  have hl := log_pos hL
  have hlog := log_le_log (zero_lt_one.trans_le hr) hrN
  rw [log_pow] at hlog
  have hfloor := Nat.floor_le (logb_nonneg hL hr)
  have hceil := Nat.lt_floor_add_one (logb (L : ℝ) r)
  have hf : (⌊logb (L : ℝ) r⌋₊ : ℝ) * log L ≤ log r :=
    (le_div_iff₀ hl).mp hfloor
  have hc : log r < ((⌊logb (L : ℝ) r⌋₊ : ℝ) + 1) * log L :=
    (div_lt_iff₀ hl).mp hceil
  refine ⟨?_, hf, hc⟩
  have hjN : (⌊logb (L : ℝ) r⌋₊ : ℝ) ≤ N := by nlinarith only [hf, hlog, hl]
  exact_mod_cast hjN

private theorem box_rounding {L : ℕ} (hL : 1 < (L : ℝ)) {r Br : ℝ}
    (hr : 1 ≤ r) (hBr : 1 ≤ Br) :
    let J := mobWaveBoxLevel L r Br
    log r + log Br / 3 ≤ (J : ℝ) * log L ∧
    (J : ℝ) * log L < log r + log Br / 3 + log L := by
  have hl := log_pos hL
  have hBr₀ := zero_lt_one.trans_le hBr
  have hr₀ := zero_lt_one.trans_le hr
  have hx : 1 ≤ r * Br ^ (1 / 3 : ℝ) :=
    one_le_mul_of_one_le_of_one_le hr (one_le_rpow hBr (by norm_num))
  let J := mobWaveBoxLevel L r Br
  have hlo : log (r * Br ^ (1 / 3 : ℝ)) ≤ (J : ℝ) * log L :=
    (div_le_iff₀ hl).mp (Nat.le_ceil _)
  have hhi : ((J : ℝ) - 1) * log L < log (r * Br ^ (1 / 3 : ℝ)) :=
    (lt_div_iff₀ hl).mp (sub_lt_iff_lt_add.mpr (Nat.ceil_lt_add_one (logb_nonneg hL hx)))
  rw [log_mul hr₀.ne' (rpow_pos_of_pos hBr₀ _).ne', log_rpow hBr₀] at hlo hhi
  exact ⟨by linarith only [hlo], by linarith only [hhi]⟩

/-- The wave box stays strictly below the top of the grid, with comparable stiffness.
The margin at the original level is used to pay for the rounding of the larger box. -/
theorem choose_box {n L m : ℕ} (hn : 3 ≤ n) (hL : 2 ≤ L) {H : ℝ}
    (hH : 2 ≤ H) (hm : 1 ≤ m) (M : ℝ) :
    ∃ T > (1 : ℝ), ∀ (β r : ℝ) (B : ℕ → ℝ),
      let N := gridTop n L H β
      let j := ⌊logb L r⌋₊
      H ≤ β → 1 ≤ r → r ≤ (L : ℝ) ^ N →
      (∀ q ≤ N, IsRemaining n β ((L : ℝ) ^ q) (B q)) → T ≤ B j →
      ∀ R, IsFullWeakPeriod n L m H β R →
      ∃ Br, IsRemaining n β r Br ∧
        let J := mobWaveBoxLevel L r Br
        j ≤ J ∧ J < N ∧ M ≤ B J ∧ 2 ≤ B J ∧
        B J ≤ Br ∧ Br ≤ B j ∧ B j ≤ 2 * B J ∧
        log r + log Br / 3 ≤ (J : ℝ) * log L ∧
        (J : ℝ) * log L < log r + log Br / 3 + log L := by
  have hL' : 1 < (L : ℝ) := by exact_mod_cast (show 1 < L by omega)
  have hl := log_pos hL'
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  let A := ((n : ℝ) - 2) * (2 * log L + 1)
  have hA : 0 < A := mul_pos (by linarith) (by linarith)
  obtain ⟨Tmargin, hTm, hmargin⟩ :=
    LocFullPeriodMargin.proof n L hn hL H hH m hm 2 (by norm_num)
  have he := LocScore.logPower_eventually_le 1 (a := 1) (ε := (4 * A)⁻¹)
    (by norm_num) (by positivity)
  have he' : ∀ᶠ x : ℝ in atTop, A * (1 + log x) ≤ x / 2 := by
    filter_upwards [he, tendsto_log_atTop.eventually_ge_atTop 1] with x hx hlog
    rw [rpow_one, rpow_one] at hx
    have hA4 : 0 < 4 * A := by positivity
    have hh : log x * (4 * A) ≤ x :=
      (le_div_iff₀ hA4).mp (by simpa only [div_eq_inv_mul] using hx)

    nlinarith only [hh, mul_le_mul_of_nonneg_left hlog hA.le]
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    (he'.and ((tendsto_log_atTop.eventually_ge_atTop (2 * log L)).and
      (eventually_ge_atTop (max Tmargin (2 * max M 2)))))
  refine ⟨max 2 T, by linarith [le_max_left (2 : ℝ) T], ?_⟩
  intro β r B N j hβ hr hrN hrem hlarge R hfull
  have hx := (le_max_right _ _).trans hlarge
  obtain ⟨hsmall, hxlog, hxlarge⟩ := hT (B j) hx
  obtain ⟨hjN, hjlo, hjhi⟩ := initial_level hL' hr hrN
  have hBj : 2 ≤ B j := hH.trans
    (LocScore.remaining_ge_H hn hL hH hβ hjN (hrem j hjN))
  have hxpos : 0 < B j := by linarith
  obtain ⟨Br, hBr, hHBr⟩ := remaining_inside_grid hn hL hH hβ hr hrN
  have hBr1 : 1 ≤ Br := by linarith
  have hBr₀ : 0 < Br := by linarith
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  have hjr : (L : ℝ) ^ j ≤ r := by
    apply (log_le_log_iff (by positivity) hr₀).mp
    rwa [log_pow]
  have hBrj := (LocPressureNodes.remaining_change hn hBr (hrem j hjN) hBr1 hjr).1
  have hBrlog := log_le_log hBr₀ hBrj
  let J := mobWaveBoxLevel L r Br
  obtain ⟨hJlo, hJhi⟩ := box_rounding hL' hr hBr1
  have hjJ' : (j : ℝ) ≤ J := by
    nlinarith only [hjlo, hJlo, hl, log_nonneg hBr1]
  have hjJ : j ≤ J := by exact_mod_cast hjJ'
  have hmar := hmargin β hβ j hjN (B j) (hrem j hjN)
    ((le_max_left _ _).trans hxlarge) R R hfull hfull
  have hreserve := log_le_log (rpow_pos_of_pos hxpos 2) hmar.2.2.2.2
  rw [log_rpow hxpos, log_pow, Nat.cast_sub hjN] at hreserve
  have hJN' : (J : ℝ) < N := by
    nlinarith only [hJhi, hjhi, hBrlog, hxlog, hreserve, hl]
  have hJN : J < N := by exact_mod_cast hJN'
  have hb : 2 ≤ B J := hH.trans
    (LocScore.remaining_ge_H hn hL hH hβ hJN.le (hrem J hJN.le))
  have hpowJ : 0 < (L : ℝ) ^ J := by positivity
  have hrs : r ≤ (L : ℝ) ^ J := by
    apply (log_le_log_iff hr₀ hpowJ).mp
    rw [log_pow]
    linarith only [hJlo, log_nonneg hBr1]
  have hbj := LocPressureNodes.remaining_change hn (hrem J hJN.le) (hrem j hjN)
    (by linarith) (hjr.trans hrs)
  have hbr := (LocPressureNodes.remaining_change hn (hrem J hJN.le) hBr
    (by linarith) hrs).1
  rw [log_div hpowJ.ne' (pow_ne_zero _ (by positivity : (L : ℝ) ≠ 0)),
    log_pow, log_pow] at hbj
  have hdiff : B j - B J ≤ A * (1 + log (B j)) := by
    have hspan : (J : ℝ) * log L - (j : ℝ) * log L ≤
        (2 * log L + 1) * (1 + log (B j)) := by
      nlinarith only [hJhi, hjhi, hBrlog, mul_nonneg hl.le (log_nonneg (by linarith : 1 ≤ B j)),
        log_nonneg (by linarith : 1 ≤ B j)]
    exact hbj.2.trans (by
      dsimp [A]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hspan (by linarith))
  have hcomp : B j ≤ 2 * B J := by linarith only [hdiff, hsmall]
  have hMlarge : 2 * max M 2 ≤ B j := (le_max_right _ _).trans hxlarge
  have hMb : M ≤ B J := by linarith only [hcomp, hMlarge, le_max_left M (2 : ℝ)]
  exact ⟨Br, hBr, hjJ, hJN, hMb, hb, hbr, hBrj, hcomp, hJlo, hJhi⟩

end SigmaModel.MobWaveScaleBounds
