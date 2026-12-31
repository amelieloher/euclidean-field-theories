module

public import YMFlow.M1.Statements.Kernels
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Quadratic, last claim: `‖F‖_(4) ≤ C(ν) ‖F‖_ν` (note:731)

Pointwise `(1+t)^4 ≤ C(ν) e^{νt}` (note:733), summed termwise.
-/

public section

open scoped ENNReal

namespace YMFlow.M1.Quadratic

private theorem pow_le_exp (ν : ℝ) (hν : 0 < ν) (t : ℝ) (ht : 0 ≤ t) :
    (1 + t) ^ 4 ≤ 8 * max 1 (24 / ν ^ 4) * Real.exp (ν * t) := by
  have h1 : (1 + t) ^ 4 ≤ 8 * (1 + t ^ 4) := by
    nlinarith [sq_nonneg (t - 1), sq_nonneg (t ^ 2 - 1), sq_nonneg t, sq_nonneg (t + 1)]
  have h2 : 1 + (ν * t) ^ 4 / 24 ≤ Real.exp (ν * t) := by
    have := Real.sum_le_exp_of_nonneg (x := ν * t) (by positivity) 5
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at this
    have hx : 0 ≤ ν * t := by positivity
    push_cast at this
    nlinarith [pow_nonneg hx 2, pow_nonneg hx 3]
  set m := max 1 (24 / ν ^ 4) with hm
  have hm1 : 1 ≤ m := le_max_left _ _
  have hm2 : 24 / ν ^ 4 ≤ m := le_max_right _ _
  have h5 : t ^ 4 ≤ m * ((ν * t) ^ 4 / 24) := by
    have hν4 : 0 < ν ^ 4 := by positivity
    have : t ^ 4 = (24 / ν ^ 4) * ((ν * t) ^ 4 / 24) := by field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_right hm2 (by positivity)
  have h6 : 1 + t ^ 4 ≤ m * Real.exp (ν * t) := by
    nlinarith [mul_le_mul_of_nonneg_left h2 (le_trans zero_le_one hm1)]
  calc (1 + t) ^ 4 ≤ 8 * (1 + t ^ 4) := h1
    _ ≤ 8 * (m * Real.exp (ν * t)) := by gcongr
    _ = 8 * m * Real.exp (ν * t) := by ring

theorem norm4_le_wnorm (ν : ℝ) (hν : 0 < ν) :
    ∃ Cν : ℝ, 0 < Cν ∧ ∀ F : _root_.YMFlow.Kern,
      F.norm4 ≤ ENNReal.ofReal Cν * F.wnorm ν := by
  refine ⟨8 * max 1 (24 / ν ^ 4), by positivity, fun F => ?_⟩
  unfold _root_.YMFlow.Kern.norm4
  refine iSup_le fun e => ?_
  calc ∑' e' : _root_.YMFlow.Link ℤ, ENNReal.ofReal ((1 + (_root_.YMFlow.ldist e e' : ℝ)) ^ 4) *
        (‖F e e'‖₊ : ℝ≥0∞)
      ≤ ∑' e' : _root_.YMFlow.Link ℤ, ENNReal.ofReal (8 * max 1 (24 / ν ^ 4)) *
        (ENNReal.ofReal (Real.exp (ν * _root_.YMFlow.ldist e e')) * (‖F e e'‖₊ : ℝ≥0∞)) := by
        refine ENNReal.tsum_le_tsum fun e' => ?_
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        gcongr
        exact pow_le_exp ν hν _ (Nat.cast_nonneg _)
    _ = ENNReal.ofReal (8 * max 1 (24 / ν ^ 4)) *
        ∑' e' : _root_.YMFlow.Link ℤ, ENNReal.ofReal (Real.exp (ν * _root_.YMFlow.ldist e e')) *
          (‖F e e'‖₊ : ℝ≥0∞) := ENNReal.tsum_mul_left
    _ ≤ _ := by
        gcongr
        unfold _root_.YMFlow.Kern.wnorm
        exact le_trans (le_max_left _ _) (le_iSup (fun e => max
          (∑' e' : _root_.YMFlow.Link ℤ, ENNReal.ofReal (Real.exp (ν * _root_.YMFlow.ldist e e')) *
            (‖F e e'‖₊ : ℝ≥0∞))
          (∑' e' : _root_.YMFlow.Link ℤ, ENNReal.ofReal (Real.exp (ν * _root_.YMFlow.ldist e' e)) *
            (‖F e' e‖₊ : ℝ≥0∞))) e)

end YMFlow.M1.Quadratic
