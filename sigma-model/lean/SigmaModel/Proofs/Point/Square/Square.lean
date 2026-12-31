module

public import SigmaModel.Statements.Point.Prediction
import SigmaModel.Proofs.Loc.Score.Scales

/-! PointSquare, L7602–L7609: a logarithmic extension of the observation grid. -/

public section

namespace SigmaModel

open Real Filter

private theorem pointSquare_threshold {n L : ℕ} (hn : 3 ≤ n)
    {H a P : ℝ} (hH : 2 ≤ H) (hP : 0 < P) :
    ∃ B₀ : ℝ, 1 < B₀ ∧ ∀ B ≥ B₀, 2 * H ≤ B ∧
      (P + 2) * log B + log L ≤ logLength n B - logLength n (B / 2) ∧
      log (16 / a) ≤ logLength n (B / 2) := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  let d := (n : ℝ) - 2
  have hd : 0 < d := by dsimp [d]; linarith
  let c := d * (P + 2)
  have hc : 0 < c := by dsimp [c]; positivity
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    (LocScore.logPower_eventually_le 1 (a := 1) (ε := c⁻¹) one_pos (inv_pos.mpr hc))
  let B₀ := max (2 * H) (max T (max (log 2 + d * log L)
    (d * log (16 / a))))
  have hB₀ : 2 * H ≤ B₀ := le_max_left ..
  refine ⟨B₀, by linarith, ?_⟩
  intro B hB
  have hBH := hB₀.trans hB
  have hBpos : 0 < B := by linarith
  have hBhalf : 0 < B / 2 := by positivity
  have hT' := hT B ((le_max_left T _).trans ((le_max_right _ _).trans hB))
  rw [rpow_one, rpow_one, inv_mul_eq_div] at hT'
  have hlog := (le_div_iff₀ hc).mp hT'
  have hlogL : log 2 + d * log L ≤ B :=
    (le_max_left _ _).trans ((le_max_right T _).trans ((le_max_right _ _).trans hB))
  have hloga : d * log (16 / a) ≤ B :=
    (le_max_right _ _).trans ((le_max_right T _).trans ((le_max_right _ _).trans hB))
  have hπ : 3 < π := pi_gt_three
  have hdiff : logLength n B - logLength n (B / 2) =
      (π * B - log 2) / d := by
    unfold logLength d
    rw [log_div hBpos.ne' two_ne_zero, ← sub_div]
    ring
  refine ⟨hBH, ?_, ?_⟩
  · rw [hdiff, le_div_iff₀ hd]
    dsimp [c] at hlog
    nlinarith only [hlog, hlogL, mul_nonneg (show 0 ≤ π - 2 by linarith) hBpos.le]
  · change log (16 / a) ≤ (2 * π * (B / 2) - log (B / 2)) / d
    rw [le_div_iff₀ hd]
    nlinarith only [hloga, log_le_sub_one_of_pos hBhalf, hBpos.le,
      mul_nonneg (show 0 ≤ π - 2 by linarith) hBpos.le]

private theorem pointSquare_increment {L : ℕ} (hL : 2 ≤ L) {P B : ℝ}
    (hP : 0 < P) (hB : 1 < B) :
    let k := ⌈(P + 2) * logb (L : ℝ) B⌉₊
    0 < k ∧ (P + 2) * log B ≤ (k : ℝ) * log L ∧
      (k : ℝ) * log L ≤ (P + 2) * log B + log L := by
  have hL' : 1 < (L : ℝ) := by exact_mod_cast (show 1 < L by omega)
  have hl := log_pos hL'
  have h : 0 < (P + 2) * log B / log L :=
    div_pos (mul_pos (by linarith) (log_pos hB)) hl
  simp only [logb, ← mul_div_assoc]
  refine ⟨Nat.ceil_pos.mpr h, ?_, ?_⟩
  · exact (div_le_iff₀ hl).mp (Nat.le_ceil _)
  · have hceil := Nat.ceil_lt_add_one h.le
    calc
      _ ≤ ((P + 2) * log B / log L + 1) * log L :=
        mul_le_mul_of_nonneg_right hceil.le hl.le
      _ = _ := by rw [add_mul, div_mul_cancel₀ _ hl.ne', one_mul]

theorem PointSquare.proof : PointSquare.Stmt := by
  intro n L hn hL H a P hH ha hP
  obtain ⟨B₀, hB₀, hthreshold⟩ := pointSquare_threshold (L := L) (a := a) hn hH hP
  refine ⟨B₀, hB₀, ?_⟩
  intro β hβ j hj B hrem hB J
  have hB' : 1 < B := hB₀.trans_le hB
  have hBpos : 0 < B := by linarith
  have hL' : 1 < (L : ℝ) := by exact_mod_cast (show 1 < L by omega)
  have hLpos : 0 < (L : ℝ) := by linarith
  have hl := log_pos hL'
  obtain ⟨hBH, hdiff, hmargin⟩ := hthreshold B hB
  let k := ⌈(P + 2) * logb (L : ℝ) B⌉₊
  have hJ : J = j + k := rfl
  obtain ⟨hk, hklo, hkhi⟩ := pointSquare_increment hL hP hB'
  have hbranch : (2 * π)⁻¹ ≤ H := by
    have hp : 1 < 2 * π := by linarith [pi_gt_three]
    have hi := inv_lt_one_of_one_lt₀ hp
    linarith
  have hhalfbranch : (2 * π)⁻¹ ≤ B / 2 := by linarith
  have hΦH : logLength n H ≤ logLength n (B / 2) :=
    (logLength_strictMonoOn hn).monotoneOn hbranch hhalfbranch (by linarith)
  have hlogJ : log ((L : ℝ) ^ J) = (j : ℝ) * log L + (k : ℝ) * log L := by
    rw [hJ, log_pow, Nat.cast_add, add_mul]
  have hlogj : log ((L : ℝ) ^ j) = (j : ℝ) * log L := log_pow ..
  have hremaining : logLength n (B / 2) ≤ logLength n β - log ((L : ℝ) ^ J) := by
    have heq := hrem.2.2.2
    rw [hlogj] at heq
    rw [hlogJ]
    change (k : ℝ) * log L ≤ _ at hkhi
    linarith only [heq, hdiff, hkhi]
  have hJN : J ≤ gridTop n L H β := by
    unfold gridTop
    apply Nat.le_floor
    apply (le_div_iff₀ hl).2
    rw [← log_pow]
    linarith only [hΦH, hremaining]
  refine ⟨by rw [hJ]; omega, hJN, ?_, ?_, ?_⟩
  · apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_mul (pow_ne_zero _ hLpos.ne') (rpow_pos_of_pos hBpos _).ne',
      log_rpow hBpos, hlogJ, hlogj]
    linarith only [hklo]
  · have hpos : 0 < a * rBeta n β / 16 := by unfold rBeta; positivity
    apply (log_le_log_iff (by positivity) hpos).mp
    rw [rBeta, log_div (mul_pos ha (exp_pos _)).ne' (by norm_num),
      log_mul ha.ne' (exp_ne_zero _), log_exp]
    rw [log_div (by norm_num : (16 : ℝ) ≠ 0) ha.ne'] at hmargin
    linarith only [hmargin, hremaining]
  · obtain ⟨B', hB'⟩ := exists_isRemaining hn
      (one_le_pow₀ hL'.le) hrem.2.1
      (((logLength_strictMonoOn hn).monotoneOn (Set.mem_Ici.mpr le_rfl)
        hhalfbranch hhalfbranch).trans hremaining)
    refine ⟨B', hB', (logLength_strictMonoOn hn).le_iff_le hhalfbranch hB'.2.2.1 |>.mp ?_⟩
    rwa [hB'.2.2.2]

end SigmaModel
