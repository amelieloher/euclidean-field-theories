module

public import SigmaModel.Statements.Count.Continuity

/-! # CountContinuityApproximation and CountContinuityJoinTail
The approximation and tuple tail estimates of L7064–L7078. -/

public section

open scoped ENNReal

namespace SigmaModel

theorem CountContinuityApproximation.proof : CountContinuityApproximation.Stmt :=
  countContinuityApproximation

theorem CountContinuityJoinTail.proof : CountContinuityJoinTail.Stmt := by
  intro ι items mass B h A
  classical
  calc
    (∑' t, if A < items t then mass t else 0) ≤
        ∑' t, ((2 : ℝ≥0∞) ^ A)⁻¹ * ((2 : ℝ≥0∞) ^ items t * mass t) := by
      apply ENNReal.tsum_le_tsum
      intro t
      split_ifs with ht
      · have hp : (2 : ℝ≥0∞) ^ A ≤ 2 ^ items t :=
          pow_le_pow_right₀ (by norm_num) ht.le
        calc
          mass t = ((2 : ℝ≥0∞) ^ A)⁻¹ * (2 ^ A * mass t) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]
          _ ≤ _ := by gcongr
      · exact bot_le
    _ = _ := ENNReal.tsum_mul_left
    _ ≤ _ := mul_le_mul' le_rfl h

end SigmaModel
