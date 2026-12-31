module

public import SigmaModel.Proofs.Bg.Oper.Kernels.NormPairing

/-!
# HSKernelCompact (L3229–L3234)

The rank-one expansion in an input Hilbert basis converges in operator norm.
-/

public section

open MeasureTheory Filter InnerProductSpace
open scoped InnerProductSpace

namespace SigmaModel.Bg

namespace KernelProof

variable {ι E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

omit [CompleteSpace F] in
private theorem rankOne_sum_bound (e : HilbertBasis ι ℂ E) (A : E →L[ℂ] F) (s : Finset ι) :
    ‖∑ i ∈ s, rankOne ℂ (A (e i)) (e i)‖ ≤ √(∑ i ∈ s, ‖A (e i)‖ ^ 2) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun f => ?_
  simp only [sum_apply, rankOne_apply]
  calc
    ‖∑ i ∈ s, ⟪e i, f⟫_ℂ • A (e i)‖ ≤ ∑ i ∈ s, ‖⟪e i, f⟫_ℂ‖ * ‖A (e i)‖ := by
      simpa only [norm_smul] using norm_sum_le s (fun i => ⟪e i, f⟫_ℂ • A (e i))
    _ ≤ √(∑ i ∈ s, ‖⟪e i, f⟫_ℂ‖ ^ 2) * √(∑ i ∈ s, ‖A (e i)‖ ^ 2) :=
      Real.sum_mul_le_sqrt_mul_sqrt s _ _
    _ ≤ _ := by
      rw [mul_comm _ ‖f‖]
      gcongr
      rw [← Real.sqrt_sq (norm_nonneg f)]
      apply Real.sqrt_le_sqrt
      have h := hasSum_basis_norm_sq e f
      rw [← h.tsum_eq]
      exact h.summable.sum_le_tsum s fun i _ => sq_nonneg _

private theorem compact_of_summable_sq (e : HilbertBasis ι ℂ E) (A : E →L[ℂ] F)
    (h : Summable (fun i => ‖A (e i)‖ ^ 2)) : IsCompactOperator A := by
  let R (i : ι) := rankOne ℂ (A (e i)) (e i)
  have hR : Summable R := by
    refine summable_iff_vanishing_norm.2 fun ε hε => ?_
    obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.1 h (ε ^ 2) (by positivity)
    refine ⟨s, fun t ht => (rankOne_sum_bound e A t).trans_lt ?_⟩
    rw [← Real.sqrt_sq hε.le]
    exact Real.sqrt_lt_sqrt (by positivity) ((le_abs_self _).trans_lt (hs t ht))
  have hRA : HasSum R A := by
    suffices heq : (∑' i, R i) = A by
      simpa only [heq] using hR.hasSum
    ext f : 1
    have hf := (e.hasSum_repr f).mapL A
    simp only [map_smul, HilbertBasis.repr_apply_apply] at hf
    exact ((hR.hasSum).mapL (ContinuousLinearMap.apply ℂ F f)).unique <| by
      simpa only [R, ContinuousLinearMap.apply_apply, rankOne_apply] using hf
  refine isCompactOperator_of_tendsto hRA (Eventually.of_forall fun s => ?_)
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (isCompactOperator_zero : IsCompactOperator (0 : E →L[ℂ] F))
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact ((isCompactOperator_of_locallyCompactSpace_dom (innerSL ℂ (e i))).clm_comp
      (ContinuousLinearMap.toSpanSingleton ℂ (A (e i)))).add ih

end KernelProof

open KernelProof in
theorem HSKernelCompact.proof : HSKernelCompact.Stmt := by
  intro X Y _ _ μ ν _ _ k hk A hA
  obtain ⟨ι, e, _⟩ := exists_hilbertBasis ℂ (OperatorL2 ν)
  exact compact_of_summable_sq e A (HSKernelNorm.proof X Y μ ν k hk A hA ι e).1

end SigmaModel.Bg
