module

public import SigmaModel.Proofs.Tools.GramNorm.Vector
public import SigmaModel.Proofs.Obs.Fold.KernelAlgebra

/-!
Uniform vector budgets and absolute sums for kernel applications (L1904–L1928, L1962).
-/

public section

namespace SigmaModel.ObsFold

open FormalBoundsEstimates

/-- A uniform vector budget and an absolute kernel bound control both the output vectors
and the absolute coefficient sums defining them. -/
theorem AbsBound.vectorNormLe {X X' A B : Type} {K : A → B → ℝ}
    {U : B → FormalVec X X'} {ω : Leg X X' → ℝ} {N : ℝ}
    (hK : AbsBound K) (hω : ∀ a, 1 ≤ ω a) (hN : 0 ≤ N)
    (hU : ∀ i, VectorNormLe (U i) ω N) :
    FormalVec.HasKernelSums K U ∧ ∃ M, 0 ≤ M ∧
      ∀ k, VectorNormLe (kerVec K U k) ω M := by
  obtain ⟨R, C, hR, hC, h⟩ := hK
  have hr (k : A) : Summable (fun i => |K k i|) ∧ (∑' i, |K k i|) ≤ R := by
    simpa only [zero_mul, Real.exp_zero, one_mul, Real.norm_eq_abs] using h.1 k
  have hs (k : A) : Summable (fun i => |K k i| * N) := (hr k).1.mul_right N
  refine ⟨Tools.hasKernelSums_of_vectorNormLe (fun a => zero_lt_one.trans_le (hω a))
    K hU hs, R * N, mul_nonneg hR hN, fun k => ?_⟩
  apply vec_mono (vec_kernel hω hU K k (hs k))
  rw [tsum_mul_right]
  exact mul_le_mul_of_nonneg_right (hr k).2 hN

end SigmaModel.ObsFold
