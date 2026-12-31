module

public import SigmaModel.Defs.FormCalc.Basic
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic

/-!
# Pullback rotation tests for MobCostWeakPeriod
L5390–L5398. The exterior derivative of the pullback of a linear skew
one-form uses only first derivatives.
-/

public section

open scoped InnerProductSpace
open ContinuousAlternatingMap

namespace SigmaModel.MobWeakPeriod

open FormCalc

noncomputable section

variable {ι : Type} [Fintype ι] {n : ℕ}

private def altOne : ((ι → Amb n) →L[ℝ] ℝ) →L[ℝ]
    ((ι → Amb n) [⋀^Fin 1]→L[ℝ] ℝ) :=
  (ofSubsingletonLIE (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap

private def linearRotation (A : Amb n →L[ℝ] Amb n) :
    Amb n →L[ℝ] (Amb n [⋀^Fin 1]→L[ℝ] ℝ) :=
  (ofSubsingletonLIE (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((innerSL ℝ).comp A)

def pullbackRotation (A : Amb n →L[ℝ] Amb n) (y : (ι → Amb n) → Amb n)
    (hy : ContDiff ℝ (↑(⊤ : ℕ∞)) y) : Smooth ℝ ι n 1 where
  toFun u := altOne ((innerSL ℝ (A (y u))).comp (fderiv ℝ y u))
  smooth := by
    exact altOne.contDiff.comp ((((innerSL ℝ).comp A).contDiff.comp hy).clm_comp
      (hy.fderiv_right (by simp)))

theorem pullbackRotation_apply (A : Amb n →L[ℝ] Amb n) (y : (ι → Amb n) → Amb n)
    (hy : ContDiff ℝ (↑(⊤ : ℕ∞)) y) (u : ι → Amb n)
    (v : Fin 1 → ι → Amb n) :
    (pullbackRotation A y hy).toFun u v = ⟪A (y u), fderiv ℝ y u (v 0)⟫_ℝ := by
  simp [pullbackRotation, altOne]

private theorem linearRotation_ext (A : Amb n →L[ℝ] Amb n)
    (hA : ∀ u v, ⟪A u, v⟫_ℝ = -⟪u, A v⟫_ℝ) (u : Amb n) (v : Fin 2 → Amb n) :
    extDeriv (linearRotation A) u v = 2 * ⟪A (v 0), v 1⟫_ℝ := by
  rw [extDeriv, (linearRotation A).fderiv]
  rw [alternatizeUncurryFin_apply]
  change (∑ i : Fin 2, (-1 : ℤ) ^ i.val • linearRotation A (v i) (i.removeNth v)) = _
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, Fin.val_one, pow_one, one_smul, neg_smul]
  change ⟪A (v 0), v 1⟫_ℝ + -⟪A (v 1), v 0⟫_ℝ = _
  rw [hA (v 1) (v 0), real_inner_comm (v 1) (A (v 0))]
  ring

theorem pullbackRotation_ext (A : Amb n →L[ℝ] Amb n)
    (hA : ∀ u v, ⟪A u, v⟫_ℝ = -⟪u, A v⟫_ℝ)
    (y : (ι → Amb n) → Amb n) (hy : ContDiff ℝ (↑(⊤ : ℕ∞)) y)
    (q : Config ι n) (J : Idx ι n 2) :
    (pullbackRotation A y hy).ext (fun _ => 1) q J =
      2 * ⟪A (fderiv ℝ y (ambient q) (frame q (J 0))),
        fderiv ℝ y (ambient q) (frame q (J 1))⟫_ℝ := by
  have he : (pullbackRotation A y hy).toFun =
      fun u => (linearRotation A (y u)).compContinuousLinearMap (fderiv ℝ y u) := by
    funext u
    ext v
    rfl
  rw [← Smooth.val_d]
  change (alternatizeUncurryFin
    ((fderiv ℝ (pullbackRotation A y hy).toFun (ambient q)).comp
      (speedMap (fun _ => 1)))) (fun k => frame q (J k)) = _
  have hspeed : speedMap (ι := ι) (n := n) (fun _ => 1) = ContinuousLinearMap.id ℝ _ := by
    ext u x
    simp [speedMap]
  rw [hspeed, ContinuousLinearMap.comp_id, ← extDeriv, he,
    extDeriv_pullback (linearRotation A).differentiableAt hy.contDiffAt (by simp)]
  exact linearRotation_ext A hA _ _

/-- Sum of equal-weight smooth forms. -/
def sumForm {I : Type} [Fintype I] (c : ℝ) (a : I → Smooth ℝ ι n 1) :
    Smooth ℝ ι n 1 where
  toFun := fun u => c • ∑ i, (a i).toFun u
  smooth := (ContDiff.sum (s := Finset.univ) fun i _ => (a i).smooth).const_smul c

theorem sumForm_val {I : Type} [Fintype I] (c : ℝ) (a : I → Smooth ℝ ι n 1)
    (q : Config ι n) (J : Idx ι n 1) :
    (sumForm c a).val q J = c * ∑ i, (a i).val q J := by
  simp [sumForm, Smooth.val, Smooth.coeff, ContinuousAlternatingMap.sum_apply]

theorem sumForm_ext {I : Type} [Fintype I] (c : ℝ) (a : I → Smooth ℝ ι n 1)
    (w : ι → ℝ) (q : Config ι n) (J : Idx ι n 2) :
    (sumForm c a).ext w q J = c * ∑ i, (a i).ext w q J := by
  have hd : fderiv ℝ (sumForm c a).toFun (ambient q) =
      c • ∑ i, fderiv ℝ (a i).toFun (ambient q) := by
    unfold sumForm
    dsimp only
    have he : (fun u => ∑ i, (a i).toFun u) = ∑ i, (a i).toFun := by
      funext u
      simp
    have hdiff := (ContDiff.sum (s := Finset.univ) fun i _ => (a i).smooth).differentiable
      (by simp) (ambient q)
    have hh := fderiv_const_smul hdiff c
    rw [he, fderiv_sum fun i _ => (a i).smooth.differentiable (by simp) _] at hh
    convert hh using 2
    funext u
    simp [Finset.sum_apply]
  simp only [Smooth.ext, hd, _root_.smul_apply, _root_.sum_apply,
    ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sum_apply, smul_eq_mul]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  ring

end

end SigmaModel.MobWeakPeriod
