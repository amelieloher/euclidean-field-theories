module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.Ring

/-!
# Scalar interpolation identities for Proposition 7.13

The fundamental theorem of calculus and the second-order integral
remainder used in e.exact, e.five, and e.expand (paper lines 1427–1458).
-/

open Set intervalIntegral

namespace Phi44.Proofs.Ord24

/-- Integrating the derivative recovers the difference of the endpoint values. -/
public theorem endpointDifference {f g : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ t ∈ uIcc a b, HasDerivAt f (g t) t)
    (hg : ContinuousOn g (uIcc a b)) :
    f b - f a = ∫ t in a..b, g t :=
  (integral_eq_sub_of_hasDerivAt hf hg.intervalIntegrable).symm

/-- Taylor's formula with a second-order integral remainder for either
orientation of the interval. -/
public theorem secondOrderRemainder {f g h : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ t ∈ uIcc a b, HasDerivAt f (g t) t)
    (hg : ∀ t ∈ uIcc a b, HasDerivAt g (h t) t)
    (hh : ContinuousOn h (uIcc a b)) :
    f b - f a - (b - a) * g a = ∫ t in a..b, (b - t) * h t := by
  let R := fun t => (b - t) * g t + f t
  have hR (t : ℝ) (ht : t ∈ uIcc a b) : HasDerivAt R ((b - t) * h t) t := by
    have H := (((hasDerivAt_const t b).sub (hasDerivAt_id t)).mul (hg t ht)).add (hf t ht)
    change HasDerivAt R ((0 - 1) * g t + (b - t) * h t + g t) t at H
    exact H.congr_deriv (by ring)
  calc
    _ = R b - R a := by dsimp [R]; ring
    _ = _ := endpointDifference hR ((continuous_const.sub continuous_id).continuousOn.mul hh)

end Phi44.Proofs.Ord24
