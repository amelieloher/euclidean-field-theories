module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith

/-! Pointwise comparison of normalized exponential weights for
ProbDensityRatioOscillation (P2:L5780–5785). The integral comparison adapts
the argument in SigmaModel/Proofs/Entropy/Exterior/EntropyExteriorRatio.lean. -/

public section

open MeasureTheory

namespace SigmaModel.ProbKernels

/-- A one-sided bound on the change of the energy difference relative to a
fixed point gives a one-sided comparison of the normalized densities there. -/
theorem normalized_exp_le {X : Type*} [MeasurableSpace X] (μ : Measure X) [NeZero μ]
    (W V : X → ℝ) (hW : Integrable (fun y => Real.exp (-W y)) μ)
    (hV : Integrable (fun y => Real.exp (-V y)) μ) (ε : ℝ) (x : X)
    (h : ∀ y, (W y - V y) - (W x - V x) ≤ ε) :
    Real.exp (-W x) / (∫ y, Real.exp (-W y) ∂μ) ≤
      Real.exp ε * (Real.exp (-V x) / (∫ y, Real.exp (-V y) ∂μ)) := by
  rw [← mul_div_assoc, div_le_div_iff₀ (integral_exp_pos hW) (integral_exp_pos hV),
    ← integral_const_mul, ← integral_const_mul]
  refine integral_mono (hV.const_mul _) (hW.const_mul _) fun y => ?_
  simp only [← Real.exp_add]
  exact Real.exp_le_exp.2 (by linarith [h y])

end SigmaModel.ProbKernels
