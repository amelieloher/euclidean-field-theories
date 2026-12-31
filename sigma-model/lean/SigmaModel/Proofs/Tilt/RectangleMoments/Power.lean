module

public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith

/-! Uniform power estimates for the localized tests in TiltRectangleMoments, P2:L5335–5351. -/

public section

open MeasureTheory

namespace SigmaModel.TiltRectangleMoments

/-- Powers are uniformly Lipschitz on a bounded real interval, including degree zero. -/
theorem abs_pow_sub_pow_le {a b B : ℝ} (hB : 1 ≤ B) (ha : |a| ≤ B) (hb : |b| ≤ B)
    (n : ℕ) :
    |a ^ n - b ^ n| ≤ (n : ℝ) * B ^ (n - 1) * |a - b| := by
  rw [← geom_sum₂_mul, abs_mul]
  refine mul_le_mul_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (abs_nonneg _)
  calc
    (∑ i ∈ Finset.range n, |a ^ i * b ^ (n - 1 - i)|)
        ≤ ∑ _i ∈ Finset.range n, B ^ (n - 1) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hn : i + (n - 1 - i) = n - 1 := by
        have := Finset.mem_range.mp hi
        omega
      rw [abs_mul, abs_pow, abs_pow, show B ^ (n - 1) = B ^ i * B ^ (n - 1 - i) by
        rw [← pow_add, hn]]
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) ha _) (pow_le_pow_left₀ (abs_nonneg _) hb _)
        (pow_nonneg (abs_nonneg _) _) (pow_nonneg (by linarith) _)
    _ = _ := by simp

/-- A pointwise uniform error bounds the error of expectations under any probability law. -/
theorem abs_integral_sub_le_const {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {f g : Ω → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) {d : ℝ}
    (h : ∀ x, |f x - g x| ≤ d) :
    |(∫ x, f x ∂μ) - ∫ x, g x ∂μ| ≤ d := by
  rw [← integral_sub hf hg, ← Real.norm_eq_abs]
  simpa using norm_integral_le_of_norm_le_const
    (μ := μ) (f := f - g) (Filter.Eventually.of_forall fun x => by simpa using h x)

end SigmaModel.TiltRectangleMoments
