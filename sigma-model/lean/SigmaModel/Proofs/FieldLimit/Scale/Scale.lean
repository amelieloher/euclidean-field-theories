module

public import SigmaModel.Statements.FieldLimit.Scale
public import SigmaModel.Proofs.FieldLimit.Scale.Remaining
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! FieldScale, L7883–L7888: rounding the length to the grid. -/

public section

namespace SigmaModel

open Real
open FieldScaleAux

namespace FieldScaleAux

/-- Rounding down the logarithmic level leaves between one and L cells per
unit of the unrounded length. -/
theorem field_rounding {L : ℕ} {r B : ℝ}
    (hL : 1 < (L : ℝ)) (hr : 1 ≤ r) (hB : 1 ≤ B) :
    1 ≤ fieldMin r B ∧ fieldMin r B ≤ fieldSide L r B ∧
      fieldSide L r B < L * fieldMin r B ∧ (L : ℝ) ^ fieldLevel L r B ≤ r := by
  have hm : 1 ≤ fieldMin r B := le_min hr (one_le_rpow hB (by norm_num))
  have hm0 : 0 < fieldMin r B := zero_lt_one.trans_le hm
  have hL0 : 0 < (L : ℝ) := zero_lt_one.trans hL
  have hq : 1 ≤ r / fieldMin r B := (one_le_div hm0).2 (min_le_left ..)
  have hq0 : 0 < r / fieldMin r B := zero_lt_one.trans_le hq
  have hlo := (le_div_iff₀ (log_pos hL)).mp
    (Nat.floor_le (div_nonneg (log_nonneg hq) (log_pos hL).le))
  have hhi := (div_lt_iff₀ (log_pos hL)).mp
    (Nat.lt_floor_add_one (log (r / fieldMin r B) / log L))
  change (fieldLevel L r B : ℝ) * log L ≤ _ at hlo
  change log (r / fieldMin r B) < ((fieldLevel L r B : ℝ) + 1) * log L at hhi
  have hlower := (log_le_log_iff (pow_pos hL0 _) hq0).mp
    (by rwa [log_pow])
  have hupper : r / fieldMin r B < (L : ℝ) ^ (fieldLevel L r B + 1) :=
    (log_lt_log_iff hq0 (pow_pos hL0 _)).mp (by rwa [log_pow, Nat.cast_add, Nat.cast_one])
  have hp := pow_pos hL0 (fieldLevel L r B)
  have hlow : fieldMin r B ≤ fieldSide L r B := (le_div_iff₀ hp).2 (by
    rw [mul_comm]
    exact (le_div_iff₀ hm0).mp hlower)
  have hhigh : fieldSide L r B < L * fieldMin r B := by
    apply (div_lt_iff₀ hp).2
    have := (div_lt_iff₀ hm0).mp hupper
    rw [pow_succ] at this
    linarith only [show (L : ℝ) ^ fieldLevel L r B * L * fieldMin r B =
      L * fieldMin r B * (L : ℝ) ^ fieldLevel L r B by ring, this]
  exact ⟨hm, hlow, hhigh, (hlower.trans (div_le_self (by linarith) hm))⟩

end FieldScaleAux

theorem FieldScale.proof : FieldScale.Stmt := by
  intro n hn
  refine ⟨(n : ℝ) - 2, denominator_pos hn, ?_⟩
  intro L hL H hH β r B hB hrem
  have hL' : 1 < (L : ℝ) := by exact_mod_cast (show 1 < L by omega)
  have hB1 : 1 ≤ B := by linarith
  obtain ⟨hm0, hm, hmhi, hk⟩ := field_rounding hL' hrem.1 hB1
  have hbudget : logLength n B ≤ logLength n β - log ((L : ℝ) ^ fieldLevel L r B) := by
    rw [hrem.2.2.2]
    linarith [log_le_log (by positivity) hk]
  have hHB : logLength n H ≤ logLength n B :=
    (logLength_strictMonoOn hn).monotoneOn (branch_le_one.trans (by linarith))
      (branch_le_one.trans hB1) hB
  obtain ⟨b, hb, hBb⟩ := exists_remaining_ge hn (one_le_pow₀ hL'.le) hrem.2.1
    hrem.2.2.1 hbudget
  have hlog : logLength n b - logLength n B = log (fieldSide L r B) := by
    rw [hb.2.2.2, hrem.2.2.2, fieldSide,
      log_div (by linarith [hrem.1]) (by positivity)]
    ring
  refine ⟨grid_le_of_budget hL' (hHB.trans hbudget), hm, hmhi, b, hb, hlog, hBb, ?_, ?_⟩
  · calc
      b - B ≤ ((n : ℝ) - 2) * (logLength n b - logLength n B) :=
        strength_difference_le hn hB1 hBb
      _ ≤ _ := by
        rw [hlog]
        apply mul_le_mul_of_nonneg_left _ (denominator_pos hn).le
        exact log_le_log (zero_lt_one.trans_le (hm0.trans hm)) (by linarith [hm0.trans hm])
  · exact hmhi.le.trans (mul_le_mul_of_nonneg_left
      ((min_le_right _ _).trans (rpow_le_rpow (by positivity) hBb (by norm_num))) (by positivity))

end SigmaModel
