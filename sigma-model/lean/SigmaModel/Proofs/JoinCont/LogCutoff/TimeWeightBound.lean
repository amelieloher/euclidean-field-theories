module

public import SigmaModel.Proofs.Join.Cutoff.TimeWeight

/-! # A smooth majorant of the time weight, a general fact for `JoinContLogCutoff`
(P2:L4158–4219)
-/

public section

namespace SigmaModel.JoinContLogCutoff

/-- The time weight is at most `2T / (1 + Tv²)`, the derivative of `2√T arctan (√T v)`. -/
theorem joinTimeWeight_le_two_mul_div {T : ℝ} (hT : 0 ≤ T) (v : ℝ) :
    joinTimeWeight v T ≤ 2 * T / (1 + T * v ^ 2) := by
  obtain ⟨-, h₁, h₂, -⟩ := JoinTimeWeight.proof v T hT
  have hd : 0 < 1 + T * v ^ 2 := by positivity
  rw [le_div_iff₀ hd]
  rcases le_total (T * v ^ 2) 1 with h | h
  · have := mul_le_mul h₁ (show 1 + T * v ^ 2 ≤ 2 by linarith) hd.le hT
    linarith
  · have hv : v ≠ 0 := by
      rintro rfl
      norm_num at h
    have hv2 : 0 < v ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_right (h₂ hv) hd.le
    refine this.trans ?_
    rw [inv_mul_le_iff₀ hv2]
    linarith

end SigmaModel.JoinContLogCutoff
