module

public import KPZ.Statements.Sec05.Contacts
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Diffusion in center and difference coordinates

For the two prescribed contacts in Step 2 of the proof of Proposition 5.13, the trace of the
Hessian in the two original position slices becomes one quarter of the trace
in the center slice plus the trace in the difference slice.
-/

open InnerProductSpace Laplacian

namespace KPZ.ContactSquare

private theorem affine_laplacian {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x : E) (L : Plane →L[ℝ] E) :
    Δ (fun z : Plane => f (x + L z)) 0 =
      ∑ j : Fin 2, bilinearIteratedFDerivTwo ℝ f x (L (EuclideanSpace.basisFun (Fin 2) ℝ j))
        (L (EuclideanSpace.basisFun (Fin 2) ℝ j)) := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
  apply Finset.sum_congr rfl
  intro j _
  change iteratedFDeriv ℝ 2 ((fun a => f (x + a)) ∘ L) 0 ![b j, b j] = _
  have hf' : ContDiff ℝ 2 (fun a => f (x + a)) :=
    hf.comp (contDiff_const.add contDiff_id)
  rw [L.iteratedFDeriv_comp_right hf' 0 le_rfl]
  simp only [map_zero, iteratedFDeriv_comp_add_left, add_zero,
      ContinuousMultilinearMap.compContinuousLinearMap_apply]
  rw [bilinearIteratedFDerivTwo_eq_iteratedFDeriv]
  congr 1
  ext a
  fin_cases a <;> rfl

private theorem bilinear_center_difference {E : Type*} [AddCommGroup E] [Module ℝ E]
    (H : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (u v : E) :
    (H u u + H v v) / 2 =
      (1 / 4 : ℝ) * H (u + v) (u + v) +
      H ((1 / 2 : ℝ) • (u - v)) ((1 / 2 : ℝ) • (u - v)) := by
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul]
  ring

/-- Two original slices of diffusion (1/2) give a center slice of diffusion (1/4)
and a difference slice of diffusion (1). -/
public theorem split_contact_diffusion {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x : E) (L₁ L₂ : Plane →L[ℝ] E) :
    (Δ (fun z : Plane => f (x + L₁ z)) 0 + Δ (fun z : Plane => f (x + L₂ z)) 0) / 2 =
      (1 / 4 : ℝ) * Δ (fun z : Plane => f (x + (L₁ + L₂) z)) 0 +
      Δ (fun z : Plane => f (x + ((1 / 2 : ℝ) • (L₁ - L₂)) z)) 0 := by
  simp only [affine_laplacian hf, ← Finset.sum_add_distrib, Finset.sum_div, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simpa only [add_apply, sub_apply, smul_apply] using
    bilinear_center_difference (bilinearIteratedFDerivTwo ℝ f x)
      (L₁ (EuclideanSpace.basisFun (Fin 2) ℝ j)) (L₂ (EuclideanSpace.basisFun (Fin 2) ℝ j))

end KPZ.ContactSquare
