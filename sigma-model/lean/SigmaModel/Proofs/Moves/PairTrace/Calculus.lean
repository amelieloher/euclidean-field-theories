module

public import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# A derivative with a vanishing factor (P2:L1582, L1625).
The continuous factor need only be continuous at the base point.
-/

public section

namespace SigmaModel.PairTrace

/-- A continuous factor times a differentiable factor vanishing at the base point
has a derivative even when the continuous factor need not be differentiable. -/
theorem hasDerivAt_mul_vanishing {f g : ℝ → ℝ} {x g' : ℝ}
    (hf : ContinuousAt f x) (hg : HasDerivAt g g' x) (hz : g x = 0) :
    HasDerivAt (fun t => f t * g t) (f x * g') x := by
  rw [hasDerivAt_iff_tendsto_slope] at hg ⊢
  have h : Filter.Tendsto f (nhdsWithin x {x}ᶜ) (nhds (f x)) :=
    hf.tendsto.mono_left nhdsWithin_le_nhds
  convert h.mul hg using 1
  funext t
  simp only [slope_def_field, hz, mul_zero, sub_zero]
  ring

end SigmaModel.PairTrace
