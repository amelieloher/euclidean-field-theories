module

public import SigmaModel.Defs.Scales
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Remaining-stiffness comparison and summation for L4899–L4913. -/

public section

namespace SigmaModel.CostLabelOne

open Real

/-- Remaining stiffness is decreasing with length. -/
theorem remaining_le {n : ℕ} (hn : 3 ≤ n) {β r r' B B' : ℝ}
    (h : IsRemaining n β r B) (h' : IsRemaining n β r' B') (hr : r ≤ r') :
    B' ≤ B := by
  apply ((logLength_strictMonoOn hn).le_iff_le h'.2.2.1 h.2.2.1).mp
  rw [h'.2.2.2, h.2.2.2]
  exact sub_le_sub_left (log_le_log (by linarith [h.1]) hr) _

/-- The stiffness increase over a logarithmic change of length is at most linear in the lag. -/
theorem strength_growth {n L l k : ℕ} (hn : 3 ≤ n) (hL : 2 ≤ L)
    {β B B' : ℝ} (hB : 1 ≤ B) (hl : l ≤ k)
    (hk : IsRemaining n β ((L : ℝ) ^ k) B)
    (hrem : IsRemaining n β ((L : ℝ) ^ l) B') :
    B' ≤ B + (((n : ℝ) - 2) * log L / (2 * π - 1)) * (k - l : ℕ) := by
  have hL' : 1 ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
  have hc : 0 < 2 * π - 1 := by linarith [pi_gt_three]
  have hBB' := remaining_le hn hrem hk (pow_le_pow_right₀ hL' hl)
  have hBpos : 0 < B := by linarith
  have hB'pos := hBpos.trans_le hBB'
  have hlog : log B' - log B ≤ B' - B := by
    rw [← log_div hB'pos.ne' hBpos.ne']
    apply (log_le_sub_one_of_pos (div_pos hB'pos hBpos)).trans
    rw [sub_le_iff_le_add, div_le_iff₀ hBpos]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hBB') (sub_nonneg.mpr hB)]
  have hΦ : logLength n B' - logLength n B = ((k : ℝ) - l) * log L := by
    rw [hk.2.2.2, hrem.2.2.2, log_pow, log_pow]
    ring
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hden : 0 < (n : ℝ) - 2 := by linarith
  unfold logLength at hΦ
  rw [← sub_div, div_eq_iff hden.ne', ← Nat.cast_sub hl] at hΦ
  rw [← sub_le_iff_le_add', div_mul_eq_mul_div, le_div_iff₀ hc]
  linarith only [hΦ, hlog]

end SigmaModel.CostLabelOne
