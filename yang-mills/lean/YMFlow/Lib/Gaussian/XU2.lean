module

public import YMFlow.M2.Statements.Heat
import YMFlow.Lib.Gaussian.Gaussian03
import YMFlow.Lib.Misc.Misc09
import YMFlow.Lib.Misc.Misc12

/-!
# YMFlow.Lib.Gaussian.XU2

Library subject `Gaussian`: the operator norm of a multilinear form on `𝔰𝔲(N)` against its largest coefficient, the
same text in two M2 proofs, copied here unchanged except for the namespace (and `private` dropped). Sources:

- `YMFlow.M2.Proofs.NormEquiv` (`Coord.lean`: `norm_le_card_pow`, this text; `coe_basis_le`)
- `YMFlow.M2.Proofs.Pullback` (`Pullback.lean`: `norm_le_card_pow`; `coe_basis_le`, this text)
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace YMFlow.Lib.Gaussian

open YMFlow YMFlow.M2

variable {N : ℕ}

theorem norm_le_card_pow {l : ℕ} (M : ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ)
    {c : ℝ} (c0 : 0 ≤ c) (hc : ∀ α : Fin l → LieIdx N, ‖M (fun i => lieBasis N (α i))‖ ≤ c) :
    ‖M‖ ≤ (Fintype.card (LieIdx N) : ℝ) ^ l * c := by
  refine M.opNorm_le_bound (by positivity) fun x => ?_
  rw [Lib.Gaussian.form_expand M x]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ α : Fin l → LieIdx N, ‖(∏ i, inner ℝ (lieBasis N (α i)) (x i)) * M (fun i => lieBasis N (α i))‖
      ≤ ∑ α : Fin l → LieIdx N, c * ∏ i, |inner ℝ (lieBasis N (α i)) (x i)| := by
        refine Finset.sum_le_sum fun α _ => ?_
        rw [norm_mul, mul_comm, norm_prod]
        exact mul_le_mul_of_nonneg_right (hc α) (Finset.prod_nonneg fun _ _ => abs_nonneg _)
    _ = c * ∏ i, ∑ a, |inner ℝ (lieBasis N a) (x i)| := by
        rw [← Finset.mul_sum, Finset.prod_univ_sum]
        simp [Fintype.piFinset_univ]
    _ ≤ c * ∏ i, ((Fintype.card (LieIdx N) : ℝ) * ‖x i‖) := by
        refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun _ _ => Finset.sum_nonneg fun _ _ =>
          abs_nonneg _) fun i _ => ?_) c0
        refine (Finset.sum_le_sum fun a _ => Lib.Misc.abs_inner_basis_le a (x i)).trans_eq ?_
        simp
    _ = _ := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
        simp only [Fintype.card_fin]; ring

theorem coe_basis_le {l : ℕ} (M : ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ)
    (α : Fin l → LieIdx N) : (‖M (fun i => lieBasis N (α i))‖₊ : ℝ≥0∞) ≤ ‖M‖₊ := by
  rw [ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nnnorm, coe_nnnorm]
  refine (M.le_opNorm _).trans_eq ?_
  simp [(lieBasis N).orthonormal.1]

end YMFlow.Lib.Gaussian
