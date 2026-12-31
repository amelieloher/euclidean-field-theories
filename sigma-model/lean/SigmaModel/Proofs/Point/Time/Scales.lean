module

public import SigmaModel.Defs.Point.Correlation

/-! Fixed-stiffness scale and an integrable power bound for L7861–L7865. -/

public section

open Real

namespace SigmaModel.PointTime

private theorem denominator_pos {n : ℕ} (hn : 3 ≤ n) : 0 < (n : ℝ) - 2 := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

private theorem branch_le_one : (2 * π)⁻¹ ≤ (1 : ℝ) := by
  apply (inv_le_iff_one_le_mul₀ (by positivity)).2
  linarith [pi_gt_three]

/-- The fixed stiffness anchor lies at radius exp(-Φ(H)) times the unit of length. -/
theorem anchor_remaining {n : ℕ} (hn : 3 ≤ n) {H β : ℝ}
    (hH : 1 ≤ H) (hβ : H ≤ β) :
    IsRemaining n β (exp (-logLength n H) * rBeta n β) H := by
  have hb := branch_le_one.trans hH
  have hmono := (logLength_strictMonoOn hn).monotoneOn hb (hb.trans hβ) hβ
  refine ⟨?_, hb.trans hβ, hb, ?_⟩
  · rw [rBeta, ← exp_add, one_le_exp_iff]
    linarith
  · rw [rBeta, ← exp_add, log_exp]
    ring

/-- Shorter radii have remaining stiffness at least that at the anchor. -/
theorem remaining_above {n : ℕ} (hn : 3 ≤ n) {β r H r' : ℝ}
    (h : IsRemaining n β r H) (hr' : 1 ≤ r') (hle : r' ≤ r) :
    ∃ B, IsRemaining n β r' B ∧ H ≤ B := by
  have hm := logLength_strictMonoOn hn
  have hgap : logLength n H ≤ logLength n β - log r' := by
    rw [h.2.2.2]
    linarith [log_le_log (by linarith : 0 < r') hle]
  obtain ⟨B, hB⟩ := exists_isRemaining hn hr' h.2.1
    ((hm.monotoneOn (Set.mem_Ici.mpr le_rfl) h.2.2.1 h.2.2.1).trans hgap)
  exact ⟨B, hB, (hm.le_iff_le h.2.2.1 hB.2.2.1).mp (hgap.trans_eq hB.2.2.2.symm)⟩

/-- Above a sufficiently large stiffness, Φ(b) grows at least as fast as p log b. -/
theorem log_growth {n : ℕ} (hn : 3 ≤ n) {p H B : ℝ}
    (hH : 1 ≤ H) (hHp : ((n : ℝ) - 2) * p ≤ H) (hHB : H ≤ B) :
    p * (log B - log H) ≤ logLength n B - logLength n H := by
  have hd := denominator_pos hn
  have hHpos : 0 < H := by linarith
  have hBpos := hHpos.trans_le hHB
  have hl := log_le_sub_one_of_pos (div_pos hBpos hHpos)
  rw [log_div hBpos.ne' hHpos.ne', div_sub_one hHpos.ne'] at hl
  have hl' := (le_div_iff₀ hHpos).mp hl
  have hlog := sub_nonneg.mpr (log_le_log hHpos hHB)
  have hh := mul_le_mul_of_nonneg_right hHp hlog
  have h1 := mul_le_mul_of_nonneg_right hH hlog
  have h2 := mul_le_mul_of_nonneg_right pi_gt_three.le (sub_nonneg.mpr hHB)
  rw [logLength, logLength, ← sub_div, le_div_iff₀ hd]
  nlinarith only [hl', hh, h1, h2, sub_nonneg.mpr hHB]

/-- A power of the remaining stiffness is bounded by the inverse radius ratio. -/
theorem remaining_power {n : ℕ} (hn : 3 ≤ n) {p β r H r' B : ℝ}
    (hH : 1 ≤ H) (hHp : ((n : ℝ) - 2) * p ≤ H)
    (h : IsRemaining n β r H) (h' : IsRemaining n β r' B) (hHB : H ≤ B) :
    B ^ p ≤ H ^ p * (r / r') := by
  have hg := log_growth hn hH hHp hHB
  rw [h.2.2.2, h'.2.2.2] at hg
  have he : log B * p ≤ log H * p + log (r / r') := by
    rw [log_div (by linarith [h.1]) (by linarith [h'.1])]
    linarith
  rw [rpow_def_of_pos (by linarith : 0 < B), rpow_def_of_pos (by linarith : 0 < H),
    ← exp_log (div_pos (by linarith [h.1]) (by linarith [h'.1])), ← exp_add]
  exact exp_le_exp.mpr he

end SigmaModel.PointTime
