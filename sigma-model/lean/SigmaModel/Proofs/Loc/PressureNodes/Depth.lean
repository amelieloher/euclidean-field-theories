module

public import SigmaModel.Defs.Scales
public import Mathlib.Algebra.Order.Archimedean.Basic

/-! LocPressureNodes, choosing the last useful observation scale (L3202–L3206). -/

public section

namespace SigmaModel.LocPressureNodes

open Real

/-- A depth with a bounded current side. At positive depth the side is also bounded below. -/
theorem exists_depth {L : ℕ} (hL : 2 ≤ L) {w q : ℝ} (hw : 1 ≤ w)
    (hq : (L : ℝ) ≤ q) :
    ∃ i : ℕ, 1 ≤ w / (L : ℝ) ^ i ∧ w / (L : ℝ) ^ i ≤ q ∧
      (i = 0 ∨ q / L < w / (L : ℝ) ^ i) := by
  have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hpos : 0 < (L : ℝ) := by linarith
  have hq' : 0 < q := by linarith
  have hex : ∃ i : ℕ, w ≤ (L : ℝ) ^ i * q := by
    obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt (w / q) (show 1 < (L : ℝ) by linarith)
    exact ⟨i, ((div_lt_iff₀ hq').mp hi).le⟩
  let i := Nat.find hex
  have hup := (div_le_iff₀ (pow_pos hpos i)).mpr
    (show w ≤ q * (L : ℝ) ^ i by rw [mul_comm]; exact Nat.find_spec hex)
  by_cases hi : i = 0
  · refine ⟨i, ?_, hup, Or.inl hi⟩
    simpa [hi] using hw
  · have hpred : i - 1 < i := by omega
    have hlo := lt_of_not_ge (Nat.find_min hex hpred)
    have hpow : (L : ℝ) ^ i = (L : ℝ) ^ (i - 1) * L := by
      rw [← pow_succ, show i - 1 + 1 = i by omega]
    have hlow : q / L < w / (L : ℝ) ^ i := by
      rw [div_lt_div_iff₀ hpos (pow_pos hpos _), hpow]
      calc
        _ = ((L : ℝ) ^ (i - 1) * q) * L := by ring
        _ < _ := mul_lt_mul_of_pos_right hlo hpos
    exact ⟨i, ((le_div_iff₀ hpos).2 (by simpa using hq)).trans hlow.le,
      hup, Or.inr hlow⟩

/-- A scale no longer than a period with remaining stiffness at least H lies in the grid. -/
theorem depth_le_top {n L i : ℕ} (hn : 3 ≤ n) (hL : 2 ≤ L) {β H B w : ℝ}
    (hH : (2 * π)⁻¹ ≤ H) (hHB : H ≤ B) (hB : IsRemaining n β w B)
    (hi : (L : ℝ) ^ i ≤ w) : i ≤ gridTop n L H β := by
  have hL' : (1 : ℝ) < L := by exact_mod_cast hL
  have hlog := log_pos hL'
  have hpow : 0 < (L : ℝ) ^ i := pow_pos (by linarith) _
  have h := log_le_log hpow hi
  rw [log_pow] at h
  have hΦ := (logLength_strictMonoOn hn).monotoneOn hH hB.2.2.1 hHB
  have hbound : (i : ℝ) * log L ≤ logLength n β - logLength n H := by
    linarith only [h, hΦ, hB.2.2.2]
  unfold gridTop
  have hnum : 0 ≤ logLength n β - logLength n H :=
    (mul_nonneg (Nat.cast_nonneg _) hlog.le).trans hbound
  exact (Nat.le_floor_iff (div_nonneg hnum hlog.le)).2 ((le_div_iff₀ hlog).2 hbound)

/-- The change in remaining stiffness is bounded by the logarithm of the ratio of lengths. -/
theorem remaining_change {n : ℕ} (hn : 3 ≤ n) {β r w B R : ℝ}
    (hB : IsRemaining n β w B) (hR : IsRemaining n β r R)
    (hB1 : 1 ≤ B) (hrw : r ≤ w) :
    B ≤ R ∧ R - B ≤ ((n : ℝ) - 2) * log (w / r) := by
  have hr : 0 < r := zero_lt_one.trans_le hR.1
  have hw := hr.trans_le hrw
  have hmono := logLength_strictMonoOn hn
  have hBR : B ≤ R := (hmono.le_iff_le hB.2.2.1 hR.2.2.1).1
    (by linarith only [hB.2.2.2, hR.2.2.2, log_le_log hr hrw])
  have hBp := zero_lt_one.trans_le hB1
  have hRp := hBp.trans_le hBR
  have hlog := log_le_sub_one_of_pos (div_pos hRp hBp)
  rw [log_div hRp.ne' hBp.ne', ← div_self hBp.ne', ← sub_div] at hlog
  have hlog' := hlog.trans (div_le_self (sub_nonneg.mpr hBR) hB1)
  have hΦ : logLength n R - logLength n B = log (w / r) := by
    rw [hB.2.2.2, hR.2.2.2, log_div hw.ne' hr.ne']
    ring
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  unfold logLength at hΦ
  rw [← sub_div, div_eq_iff (show (n : ℝ) - 2 ≠ 0 by linarith)] at hΦ
  refine ⟨hBR, ?_⟩
  nlinarith only [hΦ, hlog',
    mul_nonneg (sub_nonneg.mpr hBR) (show 0 ≤ 2 * π - 2 by linarith [pi_gt_three])]

end SigmaModel.LocPressureNodes
