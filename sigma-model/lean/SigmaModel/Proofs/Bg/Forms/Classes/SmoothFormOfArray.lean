module

public import SigmaModel.Statements.Bg.Forms.Complex
import Mathlib.LinearAlgebra.Multilinear.Basis
import SigmaModel.Proofs.Bg.Forms.Classes.SmoothFormClass

/-!
# Smooth forms from ambient arrays

Proof of `Bg.SmoothFormOfArray` for the tangent components and smooth forms of
L213–L215 and L228–L231.
-/

public section

open scoped InnerProductSpace

namespace SigmaModel.Bg

open FormCalc

namespace SmoothFormOfArray

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] {n p : ℕ}

private noncomputable def coordBasis :
    Module.Basis (ι × Fin n) ℝ (ι → Amb n) :=
  (Pi.basis fun _ : ι => (EuclideanSpace.basisFun (Fin n) ℝ).toBasis).reindex
    (Equiv.sigmaEquivProd ι (Fin n))

open Classical in
private theorem coordBasis_apply (x : ι) (i : Fin n) :
    coordBasis (x, i) = Pi.single x (basisVec i) := by
  rw [coordBasis, Module.Basis.reindex_apply, Pi.basis_apply]
  exact congrArg (Pi.single (M := fun _ : ι => Amb n) x)
    (EuclideanSpace.basisFun_apply (Fin n) ℝ i)

private noncomputable def coordinateTensor (I : Idx ι n p) :
    ContinuousMultilinearMap ℝ (fun _ : Fin p => ι → Amb n) 𝕜 :=
  (ContinuousMultilinearMap.mkPiRing ℝ (Fin p) (1 : 𝕜)).compContinuousLinearMap
    fun k => (coordBasis.coord (I k)).toContinuousLinearMap

open Classical in
private theorem coordinateTensor_on_basis (I J : Idx ι n p) :
    coordinateTensor (𝕜 := 𝕜) I (coordBasis ∘ J) = if I = J then 1 else 0 := by
  change (∏ k, (coordBasis.coord (I k)) (coordBasis (J k))) • (1 : 𝕜) = _
  simp only [Module.Basis.coord_apply, Module.Basis.repr_self_apply]
  by_cases h : I = J
  · subst J
    simp
  · obtain ⟨k, hk⟩ := Function.ne_iff.mp h
    have hz : (∏ l : Fin p, if J l = I l then (1 : ℝ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ k) (ite_eq_right (Ne.symm hk))
    simp [hz, h]

private noncomputable def tensor (C : Idx ι n p → 𝕜) :
    ContinuousMultilinearMap ℝ (fun _ : Fin p => ι → Amb n) 𝕜 :=
  ∑ I, C I • coordinateTensor I

private theorem tensor_on_basis (C : Idx ι n p → 𝕜) (I : Idx ι n p) :
    tensor C (coordBasis ∘ I) = C I := by
  classical
  simp [tensor, coordinateTensor_on_basis, mul_ite, eq_comm]

private theorem fibre_components (q : Config ι n) (C : Idx ι n p → 𝕜)
    (hC : arr C ∈ fibre 𝕜 q p) :
    (∀ (I : Idx ι n p) (k l : Fin p), k ≠ l → C (I ∘ Equiv.swap k l) = -C I) ∧
      ∀ (I : Idx ι n p) (k : Fin p) (x : ι),
        ∑ i, (((q x : Amb n) i : ℝ) : 𝕜) * C (Function.update I k (x, i)) = 0 := by
  classical
  let c : 𝕜 := ((Real.sqrt (p.factorial : ℝ))⁻¹ : ℝ)
  have hc : c ≠ 0 :=
    RCLike.ofReal_ne_zero.mpr (inv_ne_zero
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos p))).ne')
  obtain ⟨ha, ht⟩ := hC
  refine ⟨fun I k l hkl => mul_left_cancel₀ hc ?_, fun I k x => mul_left_cancel₀ hc ?_⟩
  · rw [mul_neg]
    exact ha I k l hkl
  · rw [mul_zero, Finset.mul_sum]
    simp_rw [mul_left_comm c]
    exact ht I k x

open Classical in
private theorem tensor_radial_on_basis (q : Config ι n) (C : Idx ι n p → 𝕜)
    (hC : arr C ∈ fibre 𝕜 q p) (I : Idx ι n p) (k : Fin p) (x : ι) :
    tensor C (Function.update (coordBasis ∘ I) k (Pi.single x (q x : Amb n))) = 0 := by
  let L := LinearMap.single ℝ (fun _ : ι => Amb n) x
  have hrad : Pi.single x (q x : Amb n) = ∑ i, (q x : Amb n) i • coordBasis (x, i) := by
    change L (q x : Amb n) = _
    have hL (i : Fin n) : L (basisVec i) = coordBasis (x, i) :=
      (coordBasis_apply x i).symm
    simp_rw [← hL, ← map_smul, ← map_sum, FormClasses.sum_smul_basisVec]
  have hupdate (i : Fin n) :
      Function.update (coordBasis ∘ I) k (coordBasis (x, i)) =
        coordBasis ∘ Function.update I k (x, i) := by
    funext l
    by_cases hl : l = k
    · subst l
      simp
    · simp [Function.update_of_ne hl]
  rw [hrad]
  change (tensor C).toMultilinearMap
    (Function.update (coordBasis ∘ I) k (∑ i, (q x : Amb n) i • coordBasis (x, i))) = 0
  rw [MultilinearMap.map_update_sum]
  simp_rw [MultilinearMap.map_update_smul, hupdate]
  change ∑ i, (q x : Amb n) i • tensor C (coordBasis ∘ Function.update I k (x, i)) = 0
  simp_rw [tensor_on_basis, RCLike.real_smul_eq_coe_mul]
  exact (fibre_components q C hC).2 I k x

private theorem tensor_project_slot (q : Config ι n) (C : Idx ι n p → 𝕜)
    (hC : arr C ∈ fibre 𝕜 q p) (k : Fin p) (v : Fin p → ι → Amb n) :
    tensor C (Function.update v k ((coordBasis.constr ℝ (frame q)) (v k))) =
      tensor C v := by
  classical
  let P := coordBasis.constr ℝ (frame q)
  let T := (tensor C).toMultilinearMap
  let Pk (l : Fin p) : (ι → Amb n) →ₗ[ℝ] (ι → Amb n) :=
    if l = k then P else LinearMap.id
  have hPk (u : Fin p → ι → Amb n) :
      (fun l => Pk l (u l)) = Function.update u k (P (u k)) := by
    funext l
    by_cases hl : l = k
    · subst l
      simp [Pk]
    · simp [Pk, hl, Function.update_of_ne]
  have hmap : T.compLinearMap Pk = T := by
    apply Module.Basis.ext_multilinear (fun _ => coordBasis)
    intro I
    rw [MultilinearMap.compLinearMap_apply, hPk, Module.Basis.constr_basis]
    have hframe :
        frame q (I k) = coordBasis (I k) -
          (q (I k).1 : Amb n) (I k).2 •
            Pi.single (M := fun _ : ι => Amb n) (I k).1 (q (I k).1 : Amb n) := by
      rw [show coordBasis (I k) = Pi.single (I k).1 (basisVec (I k).2) from
        coordBasis_apply (I k).1 (I k).2]
      simp only [frame, ambFrame, ambient, tang, FormClasses.inner_basisVec,
        ← Pi.single_smul]
      exact (LinearMap.single ℝ (fun _ : ι => Amb n) (I k).1).map_sub _ _
    rw [hframe, T.map_update_sub, T.map_update_smul]
    have hz : T (Function.update (fun l => coordBasis (I l)) k
        (Pi.single (I k).1 (q (I k).1 : Amb n))) = 0 :=
      tensor_radial_on_basis q C hC I k (I k).1
    rw [hz, smul_zero, sub_zero, Function.update_eq_self]
  have hv := DFunLike.congr_fun hmap v
  rw [MultilinearMap.compLinearMap_apply, hPk] at hv
  exact hv

private theorem tensor_on_frame (q : Config ι n) (C : Idx ι n p → 𝕜)
    (hC : arr C ∈ fibre 𝕜 q p) (I : Idx ι n p) :
    tensor C (frame q ∘ I) = C I := by
  classical
  let P := coordBasis.constr ℝ (frame q)
  have h (s : Finset (Fin p)) :
      tensor C (fun k => if k ∈ s then P (coordBasis (I k)) else coordBasis (I k)) =
        C I := by
    induction s using Finset.induction_on with
    | empty => simpa [Function.comp_def] using tensor_on_basis C I
    | insert k s hk ih =>
      let v (l : Fin p) := if l ∈ s then P (coordBasis (I l)) else coordBasis (I l)
      have hupdate :
          (fun l => if l ∈ insert k s then P (coordBasis (I l)) else coordBasis (I l)) =
            Function.update v k (P (v k)) := by
        funext l
        by_cases hl : l = k
        · subst l
          simp [v, hk]
        · simp [v, hl, Function.update_of_ne]
      rw [hupdate, tensor_project_slot q C hC]
      exact ih
  simpa [P, Module.Basis.constr_basis, Function.comp_def] using h Finset.univ

private theorem component_perm (q : Config ι n) (C : Idx ι n p → 𝕜)
    (hC : arr C ∈ fibre 𝕜 q p) (I : Idx ι n p) (σ : Equiv.Perm (Fin p)) :
    C (I ∘ σ) = Equiv.Perm.sign σ • C I := by
  induction σ using Equiv.Perm.swap_induction_on' with
  | one => simp
  | mul_swap σ k l hkl ih =>
    have ha := (fibre_components q C hC).1 (I ∘ σ) k l hkl
    change C ((I ∘ σ) ∘ Equiv.swap k l) = Equiv.Perm.sign (σ * Equiv.swap k l) • C I
    rw [ha, ih, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hkl, mul_smul]
    simp

omit [Fintype ι] in
private theorem alternatization_smul (c : 𝕜)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p => ι → Amb n) 𝕜) :
    ContinuousMultilinearMap.alternatization (c • T) =
      c • ContinuousMultilinearMap.alternatization T := by
  apply ContinuousAlternatingMap.ext
  intro v
  simp only [ContinuousAlternatingMap.smul_apply,
    ContinuousMultilinearMap.alternatization_apply_apply, Finset.smul_sum,
    smul_apply]
  exact Finset.sum_congr rfl fun σ _ => smul_comm (Equiv.Perm.sign σ) c _

private theorem alternatization_on_frame (q : Config ι n) (C : Idx ι n p → 𝕜)
    (hC : arr C ∈ fibre 𝕜 q p) (I : Idx ι n p) :
    ContinuousMultilinearMap.alternatization (tensor C) (frame q ∘ I) =
      (p.factorial : ℝ) • C I := by
  have hterm (σ : Equiv.Perm (Fin p)) :
      Equiv.Perm.sign σ • tensor C ((frame q ∘ I) ∘ σ) = C I := by
    change Equiv.Perm.sign σ • tensor C (frame q ∘ (I ∘ σ)) = C I
    rw [tensor_on_frame q C hC, component_perm q C hC,
      ← mul_smul, Int.units_mul_self, one_smul]
  rw [ContinuousMultilinearMap.alternatization_apply_apply]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, RCLike.real_smul_eq_coe_mul, RCLike.ofReal_natCast]

theorem proof : SmoothFormOfArray.Stmt := by
  intro 𝕜 _ ι _ n p C hC hfibre
  let A (u : ι → Amb n) : (ι → Amb n) [⋀^Fin p]→L[ℝ] 𝕜 :=
    ((p.factorial : ℝ)⁻¹ : ℝ) •
      ∑ I, C I u • ContinuousMultilinearMap.alternatization (coordinateTensor (𝕜 := 𝕜) I)
  have hA u : A u = ((p.factorial : ℝ)⁻¹ : ℝ) •
      ContinuousMultilinearMap.alternatization (tensor (fun I => C I u)) := by
    simp only [A, tensor, map_sum, alternatization_smul]
  have hsmooth : ContDiff ℝ (↑(⊤ : ℕ∞)) A := by
    have hterm (I : Idx ι n p) : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun u =>
        C I u • ContinuousMultilinearMap.alternatization (coordinateTensor (𝕜 := 𝕜) I)) :=
      (hC I).smul contDiff_const
    exact (contDiff_const (c := ((p.factorial : ℝ)⁻¹ : ℝ))).smul
      (ContDiff.sum (s := Finset.univ) fun I _ => hterm I)
  refine ⟨⟨A, hsmooth⟩, ?_⟩
  intro q I
  change A (ambient q) (frame q ∘ I) = C I (ambient q)
  rw [hA, ContinuousAlternatingMap.smul_apply, alternatization_on_frame q _ (hfibre q),
    ← mul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)), one_smul]

end SmoothFormOfArray
end SigmaModel.Bg
