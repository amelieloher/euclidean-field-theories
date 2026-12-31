module

public import SigmaModel.Defs.Scales
import SigmaModel.Proofs.Cost.Budget.SeriesTools
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Scale bounds in the inverse-cost telescope, L4853–L4858. -/

public section

open Real Filter

namespace SigmaModel.CostExteriorTwo

/-- The stiffness grows at most linearly in the number of steps towards smaller cells. -/
theorem remaining_growth {n L i k : ℕ} {β B B' : ℝ}
    (hn : 3 ≤ n) (hL : 2 ≤ L) (hB : 1 ≤ B) (hki : k ≤ i)
    (hi : IsRemaining n β ((L : ℝ) ^ i) B)
    (hk : IsRemaining n β ((L : ℝ) ^ k) B') :
    B ≤ B' ∧ B' ≤ B + (((n : ℝ) - 2) * log L / (2 * π - 1)) * (i - k : ℕ) := by
  have hL' : 1 ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
  have hn' : 0 < (n : ℝ) - 2 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hΦ : logLength n B' - logLength n B = ((i : ℝ) - k) * log L := by
    rw [hi.2.2.2, hk.2.2.2, log_pow, log_pow]
    ring
  have hBB' : B ≤ B' := by
    apply ((logLength_strictMonoOn hn).le_iff_le hi.2.2.1 hk.2.2.1).mp
    apply sub_nonneg.mp
    rw [hΦ]
    exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hki)) (log_nonneg hL')
  refine ⟨hBB', ?_⟩
  have hc : 0 < 2 * π - 1 := by linarith [pi_gt_three]
  have hb : 0 < B := by linarith
  have hlog : log B' - log B ≤ B' - B := by
    rw [← log_div (hb.trans_le hBB').ne' hb.ne']
    apply (log_le_sub_one_of_pos (div_pos (hb.trans_le hBB') hb)).trans
    rw [sub_le_iff_le_add, div_le_iff₀ hb]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hBB') (sub_nonneg.mpr hB)]
  unfold logLength at hΦ
  rw [← sub_div, div_eq_iff hn'.ne', ← Nat.cast_sub hki] at hΦ
  rw [← sub_le_iff_le_add', div_mul_eq_mul_div, le_div_iff₀ hc]
  linarith only [hΦ, hlog]

/-- The stiffness growth preserves the trace moment up to a polynomial scale factor. -/
theorem trace_scale_growth {n L l m : ℕ} {β B B' Cstar : ℝ}
    (hn : 3 ≤ n) (hL : 2 ≤ L) (hβ : 0 < β) (hB : 1 ≤ B) (hm : m ≤ l)
    (hC : 0 ≤ Cstar)
    (hi : IsRemaining n β ((L : ℝ) ^ l) B)
    (hk : IsRemaining n β ((L : ℝ) ^ (l - m)) B') :
    let c := ((n : ℝ) - 2) * log L / (2 * π - 1)
    B' ^ Cstar * (B' / β) ≤ (B ^ Cstar * (B / β)) * (1 + c * (m : ℝ)) ^ (Cstar + 1) := by
  intro c
  have hc : 0 ≤ c := by
    dsimp [c]
    have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
    have hd : 0 < 2 * π - 1 := by linarith [pi_gt_three]
    exact div_nonneg (mul_nonneg (by linarith) (log_nonneg (by linarith))) hd.le
  have h := remaining_growth hn hL hB (Nat.sub_le l m) hi hk
  have hsub : l - (l - m) = m := by omega
  rw [hsub] at h
  have hle : B' ≤ B * (1 + c * (m : ℝ)) := by
    refine h.2.trans ?_
    nlinarith only [mul_nonneg (sub_nonneg.mpr hB) (mul_nonneg hc (Nat.cast_nonneg m))]
  have hpos : 0 < B' := by linarith [h.1]
  calc
    B' ^ Cstar * (B' / β) ≤ (B * (1 + c * (m : ℝ))) ^ Cstar *
        (B * (1 + c * (m : ℝ)) / β) := by gcongr
    _ = _ := by
      rw [mul_rpow (by linarith : 0 ≤ B) (by positivity), rpow_add (by positivity), rpow_one]
      ring

/-- At the final term of the finite telescope, the microscopic remainder has the same gain. -/
theorem remainder_scale_growth {n L l : ℕ} {β B : ℝ}
    (hn : 3 ≤ n) (hL : 2 ≤ L) (hβ : 0 < β) (hB : 1 ≤ B)
    (hi : IsRemaining n β ((L : ℝ) ^ l) B) :
    let c := ((n : ℝ) - 2) * log L / (2 * π - 1)
    ((L : ℝ) ^ l)⁻¹ ≤ (1 + c) * (B / β) := by
  intro c
  have hc : 0 ≤ c := by
    dsimp [c]
    have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
    have hd : 0 < 2 * π - 1 := by linarith [pi_gt_three]
    exact div_nonneg (mul_nonneg (by linarith) (log_nonneg (by linarith))) hd.le
  have h := (remaining_growth hn hL hB (Nat.zero_le l) hi (by
    rw [pow_zero]
    exact isRemaining_one hi.2.1)).2
  rw [Nat.sub_zero] at h
  have hp : (1 : ℝ) ≤ (L : ℝ) ^ l :=
    one_le_pow₀ (by exact_mod_cast (show 1 ≤ L by omega))
  have hl : (l : ℝ) ≤ (L : ℝ) ^ l := by
    exact_mod_cast (show l ≤ L ^ l from (l.lt_two_pow_self).le.trans
      (Nat.pow_le_pow_left hL l))
  have hle : β ≤ (1 + c) * B * ((L : ℝ) ^ l) := by
    refine h.trans ?_
    have h1 := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ (L : ℝ) ^ l from hp) (by linarith : 0 ≤ B)
    have h2 := mul_le_mul_of_nonneg_left hl hc
    have h3 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ B)
    have h4 := mul_le_mul_of_nonneg_right hB (mul_nonneg hc (Nat.cast_nonneg l))
    nlinarith only [h1, h3, h4]
  rw [inv_eq_one_div, ← mul_div_assoc, div_le_div_iff₀ (by positivity) hβ]
  simpa [mul_assoc] using hle

end SigmaModel.CostExteriorTwo
