module

public import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Weighted finite sums of profile entries

Bounds are needed only on the support of the nonnegative block weights.
The weights stay fixed when differentiating in stiffness.
-/

namespace Phi44.Proofs

/-- A bound on the support controls a nonnegative weighted sum. -/
public theorem profile_sum_abs_le {ι : Type*} [Fintype ι] (w f : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    {K : ℝ} (hf : ∀ i, w i ≠ 0 → |f i| ≤ K) :
    |∑ i, w i * f i| ≤ (∑ i, w i) * K := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [abs_mul, abs_of_nonneg (hw i)]
  by_cases h : w i = 0
  · rw [h, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left (hf i h) (hw i)

/-- Differentiation commutes with the fixed finite weighted sums. -/
public theorem profile_hasDerivAt_sum {ι : Type*} [Fintype ι] (w : ι → ℝ) (f : ι → ℝ → ℝ)
    {a : ℝ} (hf : ∀ i, DifferentiableAt ℝ (f i) a) :
    HasDerivAt (fun z => ∑ i, w i * f i z) (∑ i, w i * deriv (f i) a) a :=
  HasDerivAt.fun_sum fun i _ => (hf i).hasDerivAt.const_mul _

end Phi44.Proofs
