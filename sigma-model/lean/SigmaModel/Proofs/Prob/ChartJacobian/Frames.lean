module

public import SigmaModel.Statements.Prob.Sphere
public import SigmaModel.Proofs.Spin.Output.Graph
public import Mathlib.Analysis.InnerProductSpace.NormDet

/-!
Orthogonal frames and normal coordinates for ProbSphereChartJacobian (P2:L1840–1845).
-/

public section

namespace SigmaModel.ProbChart

open Bg LinearMap

noncomputable section

variable {n : ℕ}

theorem projection_eq_spinProj (a : Sph n) (v : Amb n) :
    ((SpinTangent a).orthogonalProjectionOnto v : Amb n) = spinProj a v := by
  have h := SpinOutput.project_coe a v
  have hdec : v = (SpinOutput.project a v : Amb n) + inner ℝ (a : Amb n) v • (a : Amb n) := by
    rw [h, spinProj, sub_add_cancel]
  have hadd := congrArg ((SpinTangent a).orthogonalProjectionOnto) hdec
  rw [map_add, map_smul, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
    Submodule.orthogonalProjectionOnto_orthogonalComplement_singleton_eq_zero,
    smul_zero, add_zero] at hadd
  rw [hadd, h]

theorem normal_tangent (a : Sph n) (v : SpinTangent a) :
    inner ℝ (a : Amb n) (v : Amb n) = 0 :=
  Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.property

theorem inner_spin_self (a : Sph n) : inner ℝ (a : Amb n) (a : Amb n) = 1 := by
  rw [real_inner_self_eq_norm_sq]
  simp

/-- Orthogonal frame with the last coordinate in the pole direction. -/
@[expose] def siteFrame (a : Sph n) (e : Amb (n-1) ≃ₗᵢ[ℝ] SpinTangent a) :
    Amb n ≃ₗ[ℝ] (Amb (n-1) × ℝ) :=
  { toLinearMap := (e.symm.toLinearMap.comp
        (SpinTangent a).orthogonalProjectionOnto.toLinearMap).prod
        (innerSL ℝ (a : Amb n)).toLinearMap
    invFun := fun p => (e p.1 : Amb n) + p.2 • (a : Amb n)
    left_inv := by
      intro v
      change (e (e.symm ((SpinTangent a).orthogonalProjectionOnto v)) : Amb n) +
        inner ℝ (a : Amb n) v • (a : Amb n) = v
      rw [LinearIsometryEquiv.apply_symm_apply, projection_eq_spinProj, spinProj, sub_add_cancel]
    right_inv := by
      intro p
      apply Prod.ext
      · simp [map_add, map_smul, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
          Submodule.orthogonalProjectionOnto_orthogonalComplement_singleton_eq_zero]
      · simp [inner_add_right, normal_tangent, real_inner_smul_right] }

theorem siteFrame_apply (a : Sph n) (e : Amb (n-1) ≃ₗᵢ[ℝ] SpinTangent a) (v : Amb n) :
    siteFrame a e v =
      (e.symm ((SpinTangent a).orthogonalProjectionOnto v), inner ℝ (a : Amb n) v) := rfl

theorem siteFrame_symm_apply (a : Sph n) (e : Amb (n-1) ≃ₗᵢ[ℝ] SpinTangent a)
    (p : Amb (n-1) × ℝ) : (siteFrame a e).symm p = (e p.1 : Amb n) + p.2 • (a : Amb n) := rfl

theorem siteFrame_symm_norm_sq (a : Sph n) (e : Amb (n-1) ≃ₗᵢ[ℝ] SpinTangent a)
    (p : Amb (n-1) × ℝ) :
    ‖(siteFrame a e).symm p‖ ^ 2 = ‖p.1‖ ^ 2 + p.2 ^ 2 := by
  rw [siteFrame_symm_apply, norm_add_sq_real, real_inner_smul_right, real_inner_comm,
    normal_tangent, mul_zero, mul_zero, add_zero, norm_smul]
  simp [Real.norm_eq_abs, sq_abs]
  exact e.norm_map _

/-- The transition between orthogonal frames has determinant of absolute value one. -/
theorem siteFrame_abs_det (a b : Sph n) (e : Amb (n-1) ≃ₗᵢ[ℝ] SpinTangent a)
    (e' : Amb (n-1) ≃ₗᵢ[ℝ] SpinTangent b) :
    |LinearMap.det ((siteFrame b e').symm.toLinearMap.comp (siteFrame a e).toLinearMap)| = 1 := by
  let M := (siteFrame b e').symm.toLinearMap.comp (siteFrame a e).toLinearMap
  have h (v : Amb n) : ‖M v‖ = ‖v‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [show M v = (siteFrame b e').symm (siteFrame a e v) from rfl,
      siteFrame_symm_norm_sq, ← siteFrame_symm_norm_sq a e,
      LinearEquiv.symm_apply_apply]
  let J : Amb n →ₗᵢ[ℝ] Amb n := ⟨M, h⟩
  rw [← LinearMap.normDet_eq_abs_det]
  exact J.normDet_eq_one

variable {I : Type*}

/-- Split the ambient field into tangent coordinates and scalar normal coordinates. -/
@[expose] def fieldFrame (a : Config I n) (e : ∀ i, Amb (n-1) ≃ₗᵢ[ℝ] SpinTangent (a i)) :
    (I → Amb n) ≃ₗ[ℝ] ((I → Amb (n-1)) × (I → ℝ)) :=
  { toFun := fun v => (fun i => (siteFrame (a i) (e i) (v i)).1,
        fun i => (siteFrame (a i) (e i) (v i)).2)
    invFun := fun p i => (siteFrame (a i) (e i)).symm (p.1 i, p.2 i)
    map_add' := by
      intro u v
      apply Prod.ext <;> funext i <;> simp
    map_smul' := by
      intro t v
      apply Prod.ext <;> funext i <;> simp
    left_inv := by
      intro v
      funext i
      exact (siteFrame (a i) (e i)).symm_apply_apply (v i)
    right_inv := by
      intro p
      apply Prod.ext
      · funext i
        exact congrArg Prod.fst ((siteFrame (a i) (e i)).apply_symm_apply (p.1 i, p.2 i))
      · funext i
        exact congrArg Prod.snd ((siteFrame (a i) (e i)).apply_symm_apply (p.1 i, p.2 i)) }

theorem fieldFrame_apply (a : Config I n)
    (e : ∀ i, Amb (n-1) ≃ₗᵢ[ℝ] SpinTangent (a i)) (v : I → Amb n) :
    fieldFrame a e v =
      (fun i => (siteFrame (a i) (e i) (v i)).1,
        fun i => (siteFrame (a i) (e i) (v i)).2) := rfl

theorem fieldFrame_symm_apply (a : Config I n)
    (e : ∀ i, Amb (n-1) ≃ₗᵢ[ℝ] SpinTangent (a i))
    (p : (I → Amb (n-1)) × (I → ℝ)) (i : I) :
    (fieldFrame a e).symm p i = (siteFrame (a i) (e i)).symm (p.1 i, p.2 i) := rfl

variable [Fintype I]

theorem fieldFrame_abs_det (a b : Config I n)
    (e : ∀ i, Amb (n-1) ≃ₗᵢ[ℝ] SpinTangent (a i))
    (e' : ∀ i, Amb (n-1) ≃ₗᵢ[ℝ] SpinTangent (b i)) :
    |LinearMap.det ((fieldFrame b e').symm.toLinearMap.comp (fieldFrame a e).toLinearMap)| =
      1 := by
  let M (i : I) := (siteFrame (b i) (e' i)).symm.toLinearMap.comp
    (siteFrame (a i) (e i)).toLinearMap
  have h : (fieldFrame b e').symm.toLinearMap.comp (fieldFrame a e).toLinearMap =
      LinearMap.pi (fun i => (M i).comp (LinearMap.proj i)) := by
    apply LinearMap.ext
    intro v
    funext i
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, fieldFrame_symm_apply,
      fieldFrame_apply, LinearMap.pi_apply, LinearMap.proj_apply, M]
  rw [h, LinearMap.det_pi, Finset.abs_prod]
  exact Finset.prod_eq_one fun i _ => siteFrame_abs_det (a i) (b i) (e i) (e' i)

end

end SigmaModel.ProbChart
