module

public import SigmaModel.Statements.Screen.Sparse
public import SigmaModel.Proofs.FormCalc.Cost.TraceRatio
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Screening trace tests
Bounds, locality, and conversion of the second moment at L6163.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.ScreenBad

open Bg FormCalc

theorem trace_test {n t w L r j : ℕ} (hn : 3 ≤ n) (hL : 2 ≤ L)
    {β B : ℝ} (hβ : 0 < β) (hB : 0 < B) (z : Site t w) :
    Measurable (screenTraceTest (n := n) L r j β B z) ∧
    (∀ q, 0 ≤ screenTraceTest (n := n) L r j β B z q ∧
      screenTraceTest L r j β B z q ≤ β) ∧
    ∀ q q' : Config (Site t w) n,
      Set.EqOn q q' (exteriorNeighbours (square z (L ^ j))) →
      screenTraceTest L r j β B z q = screenTraceTest L r j β B z q' := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hh : 0 < (L : ℝ) ^ j / B := div_pos (pow_pos hL' _) hB
  obtain ⟨hm, hb, hl⟩ :=
    (TraceRatioBounds.proof n t w (by omega) β hβ z (L ^ j) (by positivity)).1 _ hh
  have hb₁ : 1 ≤ screenLog r ((L : ℝ) ^ j) := by
    unfold screenLog
    linarith [le_max_left 0 (Real.log ((r : ℝ) / (L : ℝ) ^ j))]
  refine ⟨(measurable_const.mul hm).div_const _, fun q => ?_, fun q q' he => ?_⟩
  · unfold screenTraceTest
    exact ⟨div_nonneg (mul_nonneg hβ.le (hb q).1) (by linarith),
      (div_le_self (mul_nonneg hβ.le (hb q).1) hb₁).trans
        (mul_le_of_le_one_right hβ.le (hb q).2)⟩
  · unfold screenTraceTest
    rw [hl q q' he]

theorem second_moment {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {f : Ω → ℝ}
    (hf : Measurable f) {M : ℝ} (hM : ∀ q, ‖f q‖ ≤ M) :
    (eLpNorm f 2 μ ^ 2).toReal = ∫ q, f q ^ 2 ∂μ := by
  have hp : MemLp f 2 μ := MemLp.of_bound hf.aestronglyMeasurable M (.of_forall hM)
  rw [hp.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rw [← ENNReal.ofReal_pow (Real.rpow_nonneg (integral_nonneg fun _ => sq_nonneg _) _),
    ENNReal.toReal_ofReal (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul
      (integral_nonneg fun _ => sq_nonneg _)]
  norm_num

end SigmaModel.ScreenBad
