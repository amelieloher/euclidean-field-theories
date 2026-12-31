module

public import SigmaModel.Defs.FormCalc.Box
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Linearity and contraction for square-integrable fields, L5123–L5131. -/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.CostTraceLow

open FormCalc

variable {ι : Type} [Fintype ι] {n p : ℕ} {ν : Measure (Config ι n)}

theorem arr_add (u v : Idx ι n p → ℝ) : arr (u + v) = arr u + arr v := by
  apply WithLp.ofLp_injective
  funext I
  simp [arr, mul_add]

/-- Addition of square-integrable component fields commutes with the form projection. -/
theorem cls_add {U V : Config ι n → Idx ι n p → ℝ}
    (hU : MemLp (fun q => arr (U q)) 2 ν) (hV : MemLp (fun q => arr (V q)) 2 ν) :
    cls ν (fun q => U q + V q) = cls ν U + cls ν V := by
  have he : (fun q => arr (U q + V q)) = (fun q => arr (U q)) + (fun q => arr (V q)) :=
    funext fun q => arr_add _ _
  have hUV : MemLp (fun q => arr (U q + V q)) 2 ν := he ▸ hU.add hV
  rw [cls, dite_eq_left hUV, cls, dite_eq_left hU, cls, dite_eq_left hV, ← map_add]
  congr 1
  exact (MemLp.toLp_congr _ _ (Filter.Eventually.of_forall (congrFun he))).trans
    (MemLp.toLp_add hU hV)

/-- Projection to the form space is contractive in the integrated squared array norm. -/
theorem cls_norm_sq_le {U : Config ι n → Idx ι n p → ℝ}
    (hU : MemLp (fun q => arr (U q)) 2 ν) :
    ‖cls ν U‖ ^ 2 ≤ ∫ q, ‖arr (U q)‖ ^ 2 ∂ν := by
  unfold cls
  rw [dite_eq_left hU]
  let u := hU.toLp (fun q => arr (U q))
  calc
    _ ≤ ‖u‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _)
      ((formSpace ℝ ν p).norm_orthogonalProjectionOnto_apply_le u) 2
    _ = _ := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hU.coeFn_toLp] with q hq
      rw [show u q = arr (U q) from hq, real_inner_self_eq_norm_sq]

/-- The one-form array has the sum of the sitewise Euclidean squared norms. -/
theorem oneArr_norm_sq (u : ι → Amb n) :
    ‖arr (oneArr fun x i => u x i)‖ ^ 2 = ∑ x, ‖u x‖ ^ 2 := by
  classical
  rw [EuclideanSpace.norm_sq_eq]
  change (∑ I : Idx ι n 1, ‖((Real.sqrt (Nat.factorial 1 : ℝ))⁻¹ : ℝ) *
    u (I 0).1 (I 0).2‖ ^ 2) = _
  simp only [Nat.factorial_one, Nat.cast_one, Real.sqrt_one, inv_one, one_mul]
  let e : Idx ι n 1 ≃ ι × Fin n :=
    { toFun := fun I => I 0
      invFun := fun x _ => x
      left_inv := fun I => by funext j; fin_cases j; rfl
      right_inv := fun _ => rfl }
  calc
    _ = ∑ x : ι × Fin n, ‖u x.1 x.2‖ ^ 2 :=
      e.sum_comp (fun x => ‖u x.1 x.2‖ ^ 2)
    _ = _ := by rw [Fintype.sum_prod_type]; simp_rw [EuclideanSpace.norm_sq_eq]

end SigmaModel.CostTraceLow
