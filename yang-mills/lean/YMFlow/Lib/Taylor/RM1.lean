module

public import YMFlow.M1.Defs.Derivs
public import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# YMFlow.Lib.Taylor.RM1

Library subject `Taylor`: declarations used by other proofs and the proof declarations they need,
copied here unchanged except for their names. Sources:

- `YMFlow.M2.Proofs.GaussAverage.Deriv`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Taylor

open scoped ENNReal NNReal
open YMFlow
variable {N : ℕ}


/-- The slice function of `dirDeriv`. -/
def slice (f : Field ℤ (Lie N) → ℝ) (A : Field ℤ (Lie N)) {j : ℕ} (es : Fin j → Link ℤ)
    (Xs : Fin j → Lie N) : (Fin j → ℝ) → ℝ :=
  fun t => f (A + ∑ i, t i • atLink (es i) (Xs i))

theorem dirDeriv_eq_slice (f : Field ℤ (Lie N) → ℝ) (A : Field ℤ (Lie N)) {j : ℕ}
    (es : Fin j → Link ℤ) (Xs : Fin j → Lie N) :
    dirDeriv f A es Xs = iteratedFDeriv ℝ j (slice f A es Xs) 0 fun i => Pi.single i 1 := rfl

/-- **Homogeneity**: `D f(A)[M Y_1, …, M Y_j] = M^j D f(A)[Y_1, …, Y_j]`. -/
theorem dirDeriv_smul {f : Field ℤ (Lie N) → ℝ} {j : ℕ} (hf : SmoothSlices j f)
    (A : Field ℤ (Lie N)) (es : Fin j → Link ℤ) (Ys : Fin j → Lie N) (M : ℝ) :
    dirDeriv f A es (fun i => M • Ys i) = M ^ j * dirDeriv f A es Ys := by
  have hg : slice f A es (fun i => M • Ys i) =
      slice f A es Ys ∘ (M • ContinuousLinearMap.id ℝ (Fin j → ℝ)) := by
    funext t
    simp only [Function.comp, slice, FunLike.coe_smul, ContinuousLinearMap.coe_id',
      Pi.smul_apply, smul_eq_mul, id]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [atLink, Pi.single_smul', mul_smul]
    rw [smul_comm]
  have hc : ContDiff ℝ j (slice f A es Ys) := hf j A es Ys
  rw [dirDeriv_eq_slice, hg, ContinuousLinearMap.iteratedFDeriv_comp_right _ hc 0 le_rfl,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  simp only [FunLike.coe_smul, ContinuousLinearMap.coe_id', Pi.smul_apply, id, map_zero]
  rw [ContinuousMultilinearMap.map_smul_univ _ (fun _ => M), Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, dirDeriv_eq_slice]

end YMFlow.Lib.Taylor
