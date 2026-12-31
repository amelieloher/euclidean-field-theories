module

public import SigmaModel.Proofs.Spin.Prediction.Scales
public import SigmaModel.Statements.Lift.Chords

/-! The two adjacent strength scales and their logarithmic lags (L4271, L4276). -/

public section

namespace SigmaModel.LiftChordProof

theorem strength_lower {n L : ℕ} (hn : 3 ≤ n) (hL : 2 ≤ L)
    {s : StepScales n} {P D H M β : ℝ} {b B : ℕ → ℝ}
    (hs : LocChordScales s L P D H M β b B) {m k : ℕ}
    (hm : m ≤ s.N) (hk : k ≤ m) {u : ℝ} (hB : M + u ≤ B m) : u ≤ b k := by
  have h := SpinPredictionBounds.remaining_anti hn hL
    (hs.2.2.2 k (hk.trans hm)).2.1 (hs.2.2.2 m hm).2.1 hk
  have hd := abs_le.mp (hs.2.2.2 k (hk.trans hm)).2.2
  linarith

theorem adjacent_strength {n L : ℕ} (hn : 3 ≤ n) (hL : 2 ≤ L)
    {s : StepScales n} {P D H M β : ℝ} {b B : ℕ → ℝ}
    (hs : LocChordScales s L P D H M β b B) {i : ℕ}
    (hi : i + 1 ≤ s.N) (hB : 1 ≤ B (i + 1)) :
    |b (i + 1) - b i| ≤ 2 * M + 2 * stiffGamma n L := by
  have h := SpinPredictionBounds.remaining_spacing hn hL
    (hs.2.2.2 i (Nat.le_of_succ_le hi)).2.1 (hs.2.2.2 (i + 1) hi).2.1
    (Nat.le_succ i) hB
  have hγ := SpinPredictionBounds.gamma_pos hn hL
  have h₁ := abs_le.mp (hs.2.2.2 i (Nat.le_of_succ_le hi)).2.2
  have h₂ := abs_le.mp (hs.2.2.2 (i + 1) hi).2.2
  simp only [Nat.add_sub_cancel_left, Nat.cast_one, mul_one] at h
  exact abs_le.mpr ⟨by linarith [h.2], by linarith [h.1]⟩

theorem log_scale {b b' : ℝ} (hb : Real.exp 2 ≤ b)
    (hb' : Real.exp 2 ≤ b') (hlo : b / 2 ≤ b') (hhi : b' ≤ 2 * b) :
    1 / 2 * Real.log b ≤ Real.log b' ∧ Real.log b' ≤ 2 * Real.log b := by
  have hbp := (Real.exp_pos _).trans_le hb
  have hb'p := (Real.exp_pos _).trans_le hb'
  have hs : 2 ≤ Real.log b := (Real.le_log_iff_exp_le hbp).mpr hb
  have hlog₂ : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h₁ := Real.log_le_log (by positivity : 0 < b / 2) hlo
  have h₂ := Real.log_le_log hb'p hhi
  rw [Real.log_div hbp.ne' (by norm_num)] at h₁
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hbp.ne'] at h₂
  constructor <;> linarith

theorem lag_comparison {C b b' : ℝ} (hC : 0 ≤ C) (hs : 2 ≤ Real.log b)
    (hs' : 2 ≤ Real.log b') (hlog : Real.log b' ≤ 2 * Real.log b) :
    locLag C b' ≤ locLag (2 * C) b := by
  have h := Real.log_le_log (by linarith : 0 < Real.log b') hlog
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by linarith : Real.log b ≠ 0)] at h
  have h₂ := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hs
  unfold locLag
  apply Nat.ceil_mono
  nlinarith only [mul_le_mul_of_nonneg_left h hC, mul_le_mul_of_nonneg_left h₂ hC]

theorem lag_pos {C b : ℝ} (hC : 0 < C) (hs : 2 ≤ Real.log b) :
    1 ≤ locLag C b := by
  unfold locLag
  exact Nat.one_le_ceil_iff.mpr (mul_pos hC (Real.log_pos (by linarith)))

theorem chord_error_compare {c b b' : ℝ} (hc : 0 ≤ c) (hs : 0 ≤ Real.log b)
    (hlo : 1 / 2 * Real.log b ≤ Real.log b') :
    Real.exp (-c * Real.log b' ^ 5) ≤ Real.exp (-(c / 32) * Real.log b ^ 5) := by
  apply Real.exp_le_exp.mpr
  have h := pow_le_pow_left₀ (by positivity : 0 ≤ 1 / 2 * Real.log b) hlo 5
  rw [mul_pow] at h
  norm_num at h
  nlinarith only [mul_le_mul_of_nonneg_left h hc]

end SigmaModel.LiftChordProof
