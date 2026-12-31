module

public import Phi44.Defs.S7b.HelfferSjostrand
import Phi44.Proofs.S7b.SmoothCont.Column
import Mathlib.Logic.Equiv.Prod

/-! The squared-norm comparison for the tensor operator in paper lines
1236–1240. The slotwise Hessian estimate is adapted from
`Phi44.Proofs.S7b.HsInv.Coercivity`. -/

open MeasureTheory
open scoped ContDiff

namespace Phi44.Proofs.SmoothCont

open TransferRegularity

variable {X : Type*} [Fintype X] [DecidableEq X] {k : ℕ}

private theorem hessian_slot_ge {W : (X → ℝ) → ℝ} {c : ℝ} (hW : HessianGE c W)
    (y : X → ℝ) (v : (Fin k → X) → ℝ) (j : Fin k) :
    c * ∑ I, v I ^ 2 ≤
      ∑ I, ∑ x, v I * sitePartial (I j) (sitePartial x W) y * v (Function.update I j x) := by
  let e := Equiv.funSplitAt j X
  have hj (a : X) (r : {i // i ≠ j} → X) : (e.symm (a, r)) j = a := by
    simp [e, Equiv.funSplitAt, Equiv.piSplitAt]
  have hu (a b : X) (r : {i // i ≠ j} → X) :
      Function.update (e.symm (a, r)) j b = e.symm (b, r) := by
    funext i
    by_cases hi : i = j
    · subst i
      rw [Function.update_self, hj]
    · rw [Function.update_of_ne hi]
      simp [e, Equiv.funSplitAt, Equiv.piSplitAt, hi]
  rw [← e.symm.sum_comp (fun I => v I ^ 2), ← e.symm.sum_comp (fun I =>
    ∑ x, v I * sitePartial (I j) (sitePartial x W) y * v (Function.update I j x))]
  simp only [Fintype.sum_prod_type, hj, hu]
  rw [Finset.sum_comm (f := fun a r => v (e.symm (a, r)) ^ 2),
    Finset.sum_comm (f := fun a r => ∑ x, v (e.symm (a, r)) *
      sitePartial a (sitePartial x W) y * v (e.symm (x, r))), Finset.mul_sum]
  exact Finset.sum_le_sum fun r _ => hW y fun a => v (e.symm (a, r))

private theorem hessian_tensor_ge {W : (X → ℝ) → ℝ} {c : ℝ} (hW : HessianGE c W)
    (y : X → ℝ) (v : (Fin k → X) → ℝ) :
    (k * c) * ∑ I, v I ^ 2 ≤
      ∑ I, v I * (∑ j, ∑ x, sitePartial (I j) (sitePartial x W) y *
        v (Function.update I j x)) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ _j : Fin k, c * ∑ I, v I ^ 2 := by simp [mul_assoc, Finset.mul_sum]
    _ ≤ _ := Finset.sum_le_sum fun j _ => by
      simpa only [Finset.mul_sum, mul_assoc] using hessian_slot_ge hW y v j

private theorem hessian_matrix_apply (W : (X → ℝ) → ℝ)
    (u : (Fin k → X) → ℝ) (z : X → ℝ) (I : Fin k → X) :
    (∑ J, (∑ j, ∑ x, if Function.update I j x = J then
      sitePartial (I j) (sitePartial x W) z else 0) * u J) =
        ∑ j, ∑ x, sitePartial (I j) (sitePartial x W) z * u (Function.update I j x) := by
  classical
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- A smooth tensor satisfying the classical transfer equation is bounded
pointwise by the uniform squared norm of its forcing, provided the squared
norm of the solution is square integrable. -/
public theorem tensor_sq_le {W : (X → ℝ) → ℝ} {u F : (X → ℝ) → (Fin k → X) → ℝ} {c B : ℝ}
    (hD : HasGibbsDensity W) (hW : ContDiff ℝ ∞ W) (hc : 0 < c) (hk : 0 < k)
    (hH : HessianGE c W)
    (hu : ∀ I, ContDiff ℝ ∞ (fun z => u z I))
    (hL : MemLp (fun z => ∑ I, u z I ^ 2) 2 (gibbsLaw W))
    (hEq : ∀ z I, hsOperator W u z I = F z I)
    (hF : ∀ z, ∑ I, F z I ^ 2 ≤ B) :
    ∀ z, ∑ I, u z I ^ 2 ≤ ((k : ℝ) * c)⁻¹ ^ 2 * B := by
  classical
  let A (z : X → ℝ) (I J : Fin k → X) :=
    ∑ j, ∑ x, if Function.update I j x = J then sitePartial (I j) (sitePartial x W) z else 0
  have hA (z : X → ℝ) (I : Fin k → X) :
      ∑ J, A z I J * u z J =
        ∑ j, ∑ x, sitePartial (I j) (sitePartial x W) z * u z (Function.update I j x) :=
    hessian_matrix_apply W (u z) z I
  apply column_sq_le (A := A) (u := fun I z => u z I) (F := fun I z => F z I)
    hD hW (mul_pos (Nat.cast_pos.mpr hk) hc) hu hL _ _ hF
  · intro z
    simpa only [hA] using hessian_tensor_ge hH z (u z)
  · intro z I
    rw [hA]
    exact hEq z I

end Phi44.Proofs.SmoothCont
