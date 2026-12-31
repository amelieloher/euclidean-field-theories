module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! # PenaltyPairMoments: a power bound for polynomial moment envelopes, P2:L2688–2693. -/

public section

namespace SigmaModel.PenaltyPairMoments

open MeasureTheory
open scoped ENNReal NNReal

noncomputable section

/-- An Lp bound for a nonnegative polynomial envelope, using a single higher moment. -/
theorem power_envelope {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℝ}
    {p : ℝ≥0} {n : ℕ} (hn : 0 < n) {B : ℝ} (hB : 0 ≤ B) (hf : ∀ z, 0 ≤ f z)
    (hm : AEStronglyMeasurable f μ)
    (h : eLpNorm f (↑(p*(n : ℝ≥0))) μ ≤ ENNReal.ofReal B) :
    MemLp (fun z => f z ^ n) (p : ℝ≥0∞) μ ∧
      eLpNorm (fun z => f z ^ n) (p : ℝ≥0∞) μ ≤ ENNReal.ofReal (B^n) := by
  have he : eLpNorm (fun z => f z ^ n) (p : ℝ≥0∞) μ =
      (eLpNorm f (↑(p*(n : ℝ≥0))) μ)^n := by
    simpa only [Real.norm_of_nonneg (hf _), Real.rpow_natCast, ENNReal.rpow_natCast,
      ENNReal.ofReal_natCast, ENNReal.coe_mul, ENNReal.coe_natCast] using
      (eLpNorm_norm_rpow (p := (p : ℝ≥0∞)) f hm (q := (n : ℝ)) (by exact_mod_cast hn))
  have hle : eLpNorm (fun z => f z ^ n) (p : ℝ≥0∞) μ ≤ ENNReal.ofReal (B^n) := by
    rw [he, ENNReal.ofReal_pow hB]
    exact pow_le_pow_left' h n
  exact ⟨hle.trans_lt ENNReal.ofReal_lt_top, hle⟩

end

end SigmaModel.PenaltyPairMoments
