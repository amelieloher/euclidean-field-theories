module

public import SigmaModel.Defs.Drift.Tensors
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! Derivatives of invariant finite actions for `DriftPlaneMap` (L2257–2271). -/

public section

namespace SigmaModel.DriftPlaneMap

private noncomputable def fieldRotation {d : ℕ} {Y : Type} [Fintype Y]
    (e : Equiv.Perm Y) (R : Amb d ≃ₗᵢ[ℝ] Amb d) :
    (Y → Amb d) ≃L[ℝ] (Y → Amb d) where
  toLinearEquiv :=
    { toFun := fun v y => R (v (e y))
      invFun := fun v y => R.symm (v (e.symm y))
      left_inv := fun v => by funext y; simp
      right_inv := fun v => by funext y; simp
      map_add' := fun v w => by funext y; exact R.map_add _ _
      map_smul' := fun r v => by funext y; exact R.map_smul _ _ }
  continuous_toFun := continuous_pi fun y => R.continuous.comp (continuous_apply (e y))
  continuous_invFun := continuous_pi fun y => R.symm.continuous.comp (continuous_apply (e.symm y))

theorem derivative_relabel_rotate {d m : ℕ} {Y : Type} [Fintype Y] [DecidableEq Y]
    (f : (Y → Amb d) → ℝ) (e : Equiv.Perm Y) (R : Amb d ≃ₗᵢ[ℝ] Amb d)
    (h : ∀ v, f (fun y => R (v (e y))) = f v)
    (I : Fin m → Y) (w : Fin m → Amb d) :
    driftDerivative f (fun a => e.symm (I a)) (fun a => R (w a)) = driftDerivative f I w := by
  let U := fieldRotation e R
  have hU : f ∘ U = f := funext h
  have he := U.iteratedFDerivWithin_comp_right f (s := Set.univ) (x := 0)
    uniqueDiffOn_univ (Set.mem_univ _) m
  simp only [iteratedFDerivWithin_univ, Set.preimage_univ, map_zero, hU] at he
  unfold driftDerivative
  conv_rhs => rw [he, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 1
  funext a y
  change (Pi.single (e.symm (I a)) (R (w a)) : Y → Amb d) y =
    R ((Pi.single (I a) (w a) : Y → Amb d) (e y))
  have hy : y = e.symm (I a) ↔ e y = I a := e.eq_symm_apply
  simp only [Pi.single_apply, hy]
  split_ifs <;> simp

end SigmaModel.DriftPlaneMap
