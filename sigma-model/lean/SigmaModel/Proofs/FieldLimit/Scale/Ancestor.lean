module

public import SigmaModel.Proofs.FieldLimit.Scale.Scale
import SigmaModel.Proofs.Loc.Score.Scales
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! FieldAncestor, L7906–L7908: the rounded extension of the level-k grid. -/

public section

namespace SigmaModel

open Real Filter FieldScaleAux

namespace FieldAncestorAux

private theorem rounded_extension {L : ℕ} {m : ℝ} (hL : 1 < (L : ℝ)) (hm : 1 ≤ m) :
    let t := ⌈log (100 * m ^ 2) / log L⌉₊
    100 * m ^ 2 ≤ (L : ℝ) ^ t ∧
      (t : ℝ) * log L ≤ log 100 + 2 * log m + log L := by
  have hm0 := zero_lt_one.trans_le hm
  have hp : 0 < 100 * m ^ 2 := by positivity
  have hq : 0 ≤ log (100 * m ^ 2) / log L :=
    div_nonneg (log_nonneg (by nlinarith)) (log_pos hL).le
  have hlo := (div_le_iff₀ (log_pos hL)).mp (Nat.le_ceil (log (100 * m ^ 2) / log L))
  dsimp only
  constructor
  · apply (log_le_log_iff hp (pow_pos (zero_lt_one.trans hL) _)).1
    rwa [log_pow]
  · have h := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one hq).le (log_pos hL).le
    rw [add_mul, div_mul_cancel₀ _ (log_pos hL).ne', one_mul] at h
    refine h.trans_eq ?_
    rw [log_mul (by norm_num) (pow_ne_zero _ hm0.ne'), log_pow]
    norm_num

private theorem extension_threshold {n L : ℕ} (hn : 3 ≤ n) (hL : 1 < (L : ℝ))
    {H : ℝ} (hH : 2 ≤ H) :
    ∃ B₀ : ℝ, H ≤ B₀ ∧ ∀ B ≥ B₀,
      H ≤ B / 2 ∧
      log 100 + 3 * log L + log B / 3 ≤
        min ((n : ℝ) - 2)⁻¹ (log L) * (B / 2) ^ (2 / 3 : ℝ) := by
  let c := min ((n : ℝ) - 2)⁻¹ (log L)
  have hc : 0 < c := lt_min (inv_pos.mpr (denominator_pos hn)) (log_pos hL)
  let A := log 100 + 3 * log L + log 2 / 3
  have hA : 0 < A := by
    dsimp [A]
    linarith [log_pos (by norm_num : (1 : ℝ) < 100),
      log_pos hL, log_pos (by norm_num : (1 : ℝ) < 2)]
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp
    (LocScore.logPower_eventually_le 0 (a := 2 / 3) (ε := c / (2 * A))
      (by norm_num) (by positivity))
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp
    (LocScore.logPower_eventually_le 1 (a := 2 / 3) (ε := c)
      (by norm_num) hc)
  refine ⟨2 * max H (max T₀ T₁), ?_, ?_⟩
  · linarith [le_max_left H (max T₀ T₁)]
  intro B hB
  have hx : max H (max T₀ T₁) ≤ B / 2 := by linarith
  have hHx := (le_max_left H (max T₀ T₁)).trans hx
  have hx0 : 0 < B / 2 := by linarith
  have h₀ := hT₀ (B / 2) ((le_max_left T₀ T₁).trans ((le_max_right _ _).trans hx))
  have h₁ := hT₁ (B / 2) ((le_max_right T₀ T₁).trans ((le_max_right _ _).trans hx))
  rw [rpow_zero, div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < 2 * A)] at h₀
  rw [rpow_one] at h₁
  refine ⟨hHx, ?_⟩
  have hlog : log B = log 2 + log (B / 2) := by
    rw [← log_mul (by norm_num) hx0.ne']
    congr 1
    ring
  rw [hlog]
  change log 100 + 3 * log L + (log 2 + log (B / 2)) / 3 ≤
    c * (B / 2) ^ (2 / 3 : ℝ)
  dsimp only [A] at h₀
  linarith only [h₀, h₁, mul_nonneg hc.le (rpow_nonneg hx0.le (2 / 3 : ℝ))]

end FieldAncestorAux

open FieldAncestorAux in
theorem FieldAncestor.proof : FieldAncestor.Stmt := by
  intro n L hn hL _ H hH
  have hL' : 1 < (L : ℝ) := by exact_mod_cast (show 1 < L by omega)
  let d := (n : ℝ) - 2
  have hd : 0 < d := denominator_pos hn
  let D := 2 + (log 100 + log L) / log 2
  have hD : 0 < D := by
    dsimp [D]
    positivity
  obtain ⟨B₀, hB₀, hthreshold⟩ := extension_threshold hn hL' hH
  refine ⟨d * D, B₀, mul_pos hd hD, hB₀, ?_⟩
  intro β r B hB hrem
  let k := fieldLevel L r B
  let m := fieldSide L r B
  let t := ⌈log (100 * m ^ 2) / log L⌉₊
  let j := k + t
  change j ≤ gridTop n L H β ∧ 100 * m ^ 2 ≤ (L : ℝ) ^ (j - k) ∧ _
  obtain ⟨hhalf, hthresh⟩ := hthreshold B hB
  have hB1 : 1 ≤ B := by linarith
  have hB0 : 0 < B := by linarith
  obtain ⟨hm0, hmmin, hmhi, hk⟩ := field_rounding hL' hrem.1 hB1
  have hm : 1 ≤ m := hm0.trans hmmin
  have hmpos : 0 < m := zero_lt_one.trans_le hm
  have hmB : m ≤ L * B ^ (1 / 6 : ℝ) :=
    hmhi.le.trans (mul_le_mul_of_nonneg_left (min_le_right ..) (by positivity))
  obtain ⟨hside, ht⟩ := rounded_extension hL' hm
  change (t : ℝ) * log L ≤ log 100 + 2 * log m + log L at ht
  have hmLog := log_le_log hmpos hmB
  rw [log_mul (by positivity : (L : ℝ) ≠ 0) (rpow_pos_of_pos hB0 _).ne',
    log_rpow hB0] at hmLog
  have htB : (t : ℝ) * log L ≤ min d⁻¹ (log L) * (B / 2) ^ (2 / 3 : ℝ) := by
    refine ht.trans (le_trans ?_ hthresh)
    linarith only [hmLog]
  have hpow : (B / 2) ^ (2 / 3 : ℝ) ≤ B / 2 := by
    simpa only [rpow_one] using
      rpow_le_rpow_of_exponent_le (show 1 ≤ B / 2 by linarith) (by norm_num : (2/3:ℝ) ≤ 1)
  have htd : (t : ℝ) * log L ≤ d⁻¹ * (B / 2) :=
    htB.trans ((mul_le_mul_of_nonneg_right (min_le_left ..) (by positivity)).trans
      (mul_le_mul_of_nonneg_left hpow (inv_nonneg.mpr hd.le)))
  have hstrength := strength_difference_le hn (show 1 ≤ B / 2 by linarith)
    (show B / 2 ≤ B by linarith)
  have htd' : d * ((t : ℝ) * log L) ≤ B / 2 := by
    calc
      _ ≤ d * (d⁻¹ * (B / 2)) := mul_le_mul_of_nonneg_left htd hd.le
      _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ hd.ne', one_mul]
  have htPhi : (t : ℝ) * log L ≤ logLength n B - logLength n (B / 2) := by
    apply le_of_mul_le_mul_left _ hd
    linarith only [htd', hstrength]
  have hbudget : logLength n B ≤ logLength n β - log ((L : ℝ) ^ k) := by
    rw [hrem.2.2.2]
    linarith [log_le_log (by positivity) hk]
  have hjbudget : logLength n (B / 2) ≤ logLength n β - log ((L : ℝ) ^ j) := by
    rw [show j = k + t from rfl, log_pow, Nat.cast_add, add_mul]
    rw [log_pow] at hbudget
    linarith only [hbudget, htPhi]
  have hbranch : (2 * π)⁻¹ ≤ B / 2 := branch_le_one.trans (by linarith)
  have hHPhi := (logLength_strictMonoOn hn).monotoneOn
    (branch_le_one.trans (show 1 ≤ H by linarith)) hbranch hhalf
  obtain ⟨b, hb, hBb⟩ := exists_remaining_ge hn (one_le_pow₀ hL'.le)
    hrem.2.1 hrem.2.2.1 hbudget
  obtain ⟨b', hb', hBb'⟩ := exists_remaining_ge hn (one_le_pow₀ hL'.le)
    hrem.2.1 hbranch hjbudget
  have hdiff : logLength n b - logLength n b' = (t : ℝ) * log L := by
    rw [hb.2.2.2, hb'.2.2.2, log_pow, log_pow, show j = k + t from rfl, Nat.cast_add]
    ring
  have hbb' : b' ≤ b := ((logLength_strictMonoOn hn).le_iff_le hb'.2.2.1 hb.2.2.1).mp
    (sub_nonneg.mp (hdiff ▸ mul_nonneg (Nat.cast_nonneg t) (log_pos hL').le))
  have hlogm : log 2 ≤ log (2 * m) := log_le_log (by norm_num) (by linarith)
  have hlogm' : log m ≤ log (2 * m) := log_le_log hmpos (by linarith)
  have hconst : 0 ≤ (log 100 + log L) / log 2 := by positivity
  have htLog : (t : ℝ) * log L ≤ D * log (2 * m) := by
    have h := mul_le_mul_of_nonneg_left hlogm hconst
    rw [div_mul_cancel₀ _ (log_pos (by norm_num : (1 : ℝ) < 2)).ne'] at h
    dsimp [D]
    linarith only [ht, h, hlogm']
  have hjk : j - k = t := by dsimp [j]; omega
  refine ⟨grid_le_of_budget hL' (hHPhi.trans hjbudget), hjk ▸ hside, b, b', hb, hb', ?_, ?_⟩
  · have h := strength_difference_le hn (show 1 ≤ b' by linarith) hbb'
    rw [hdiff] at h
    exact h.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left htLog hd.le)
  · change (j : ℝ) - (k : ℝ) ≤ _
    rw [show j = k + t from rfl, Nat.cast_add, add_sub_cancel_left]
    have ht' : (t : ℝ) ≤ (B / 2) ^ (2 / 3 : ℝ) := by
      apply le_of_mul_le_mul_right _ (log_pos hL')
      exact htB.trans (by
        rw [mul_comm ((B / 2) ^ (2 / 3 : ℝ)) (log L)]
        exact mul_le_mul_of_nonneg_right (min_le_right ..) (by positivity))
    exact ht'.trans ((rpow_le_rpow (by positivity) hBb' (by norm_num)).trans
      (by linarith [rpow_nonneg (show 0 ≤ b' by linarith) (2 / 3 : ℝ)]))

end SigmaModel
