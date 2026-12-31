module

public import SigmaModel.Proofs.Bg.Forms.Classes.SmoothFormClass
public import SigmaModel.Proofs.Bg.Sphere.Parts.IntegrationByParts
import Mathlib.Analysis.Calculus.FDeriv.ContinuousAlternatingMap

/-!
Frame identities for `SmoothFormCodiff` and `SmoothFormRestrict`
(L228–L231, L5456–L5463, L5731–L5735).
-/

public section

open scoped InnerProductSpace

namespace SigmaModel.Bg.Codifferential

open FormCalc

variable {ι : Type*} {n p : ℕ}
variable {𝕜 : Type*} [RCLike 𝕜]

/-- The ambient coordinate at one site. -/
noncomputable def coord (x : ι) (i : Fin n) : (ι → Amb n) →L[ℝ] ℝ :=
  (innerSL ℝ (basisVec i)).comp (ContinuousLinearMap.proj x)

theorem coord_apply (x : ι) (i : Fin n) (u : ι → Amb n) : coord x i u = u x i := by
  simp only [coord, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    innerSL_apply_apply]
  rw [real_inner_comm, FormClasses.inner_basisVec]

open Classical in
/-- The inclusion of one site in the ambient product. -/
noncomputable def atSite (x : ι) : Amb n →L[ℝ] (ι → Amb n) :=
  ContinuousLinearMap.single ℝ (fun _ : ι => Amb n) x

open Classical in
theorem ambFrame_eq (c : ι × Fin n) (u : ι → Amb n) :
    ambFrame u c = atSite c.1 (basisVec c.2 - coord c.1 c.2 u • u c.1) := by
  rw [coord_apply]
  change Pi.single (M := fun _ : ι => Amb n) c.1 (tang (u c.1) (basisVec c.2)) = _
  rw [tang, FormClasses.inner_basisVec]
  rfl

variable [Fintype ι] in
theorem smooth_ambFrame (c : ι × Fin n) : ContDiff ℝ (↑(⊤ : ℕ∞)) (ambFrame · c) := by
  simp_rw [ambFrame_eq]
  exact (atSite c.1).contDiff.comp
    (contDiff_const.sub ((coord c.1 c.2).contDiff.smul (contDiff_apply ℝ (Amb n) c.1)))

variable [Fintype ι] in
theorem smooth_coeff (a : Smooth 𝕜 ι n p) (I : Idx ι n p) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (a.coeff I) := by
  let L : ((ι → Amb n) [⋀^Fin p]→L[ℝ] 𝕜) →L[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin p => ι → Amb n) 𝕜 :=
    ContinuousAlternatingMap.toContinuousMultilinearMapCLM ℝ
  exact (L.analyticOnNhd_uncurry_of_multilinear (s := Set.univ)).contDiff.comp
    (a.smooth.prodMk (contDiff_pi.mpr fun k => smooth_ambFrame (I k)))

variable [Fintype ι] in
theorem fderiv_ambFrame (c : ι × Fin n) (u v : ι → Amb n) :
    fderiv ℝ (ambFrame · c) u v =
      -(coord c.1 c.2 v • atSite c.1 (u c.1)) - coord c.1 c.2 u • atSite c.1 (v c.1) := by
  simp_rw [ambFrame_eq]
  have h := (atSite c.1).hasFDerivAt.comp u
    (((coord c.1 c.2).hasFDerivAt.smul (hasFDerivAt_apply c.1 u)).const_sub (basisVec c.2))
  rw [show fderiv ℝ (fun z => atSite c.1 (basisVec c.2 - coord c.1 c.2 z • z c.1)) u =
    _ from h.fderiv]
  simp [sub_eq_add_neg, add_comm]

variable [Fintype ι] in
theorem fderiv_coeff (a : Smooth 𝕜 ι n p) (I : Idx ι n p) (u v : ι → Amb n) :
    fderiv ℝ (a.coeff I) u v =
      fderiv ℝ a.toFun u v (fun k => ambFrame u (I k)) +
        ∑ k, a.toFun u (Function.update (fun j => ambFrame u (I j)) k
          (fderiv ℝ (ambFrame · (I k)) u v)) :=
  fderiv_continuousAlternatingMap_apply_apply
    (a.smooth.differentiable (by simp) u)
    (fun i => (smooth_ambFrame (I i)).differentiable (by simp) u) v

/-- The rotation taking axis `j` towards axis `i`. -/
noncomputable def coordinateRotation (i j : Fin n) : Amb n →L[ℝ] Amb n :=
  spinGenerator (basisVec j) (basisVec i)

theorem coordinateRotation_apply (i j : Fin n) (v : Amb n) :
    coordinateRotation i j v = v j • basisVec i - v i • basisVec j := by
  simp only [coordinateRotation, spinGenerator, sub_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
  rw [real_inner_comm v (basisVec j), real_inner_comm v (basisVec i)]
  simp only [FormClasses.inner_basisVec]

theorem coordinateRotation_skew (i j : Fin n) : SpinSkew (coordinateRotation i j) := by
  intro u v
  simp only [coordinateRotation_apply, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm v (basisVec i), real_inner_comm v (basisVec j),
    FormClasses.inner_basisVec]
  ring

variable [Fintype ι] in
open Classical in
theorem frame_rotation (q : Config ι n) (x : ι) (i : Fin n) :
    frame q (x, i) =
      ∑ j, (q x : Amb n) j • siteGenerator x (coordinateRotation i j) (ambient q) := by
  let v : Amb n := q x
  have hv : ⟪v, v⟫_ℝ = 1 := by simp [v]
  have hv' : ∑ j, v j * v j = 1 := by
    calc
      _ = ⟪v, ∑ j, v j • basisVec j⟫_ℝ := by
        simp only [inner_sum, inner_smul_right, FormClasses.inner_basisVec]
      _ = 1 := by rw [FormClasses.sum_smul_basisVec, hv]
  change atSite x (tang v (basisVec i)) = ∑ j, v j • atSite x (coordinateRotation i j v)
  simp only [← map_smul, ← map_sum]
  congr 1
  simp only [coordinateRotation_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_sub_distrib]
  rw [← Finset.sum_smul, hv', one_smul, tang, FormClasses.inner_basisVec]
  simp_rw [mul_comm _ (v i), ← smul_smul, ← Finset.smul_sum, FormClasses.sum_smul_basisVec]

theorem frame_sum (q : Config ι n) (x : ι) (v : Amb n) :
    ∑ i, v i • frame q (x, i) = atSite x (tang (q x) v) := by
  let P : Amb n →L[ℝ] Amb n :=
    ContinuousLinearMap.id ℝ _ - (innerSL ℝ (q x : Amb n)).smulRight (q x : Amb n)
  have h (i : Fin n) : frame q (x, i) = (atSite x ∘L P) (basisVec i) := rfl
  simp_rw [h, ← map_smul, ← map_sum, FormClasses.sum_smul_basisVec]
  rfl

theorem radial_frame_sum (q : Config ι n) (x : ι) :
    ∑ i, (q x : Amb n) i • frame q (x, i) = 0 := by
  rw [frame_sum]
  have h : tang (q x : Amb n) (q x : Amb n) = 0 := by simp [tang]
  rw [h, map_zero]

theorem proj_tang (q : Sph n) (v : Amb n) :
    tang (q : Amb n) (tang (q : Amb n) v) = tang (q : Amb n) v := by
  have h : ⟪(q : Amb n), tang (q : Amb n) v⟫_ℝ = 0 := by
    simp [tang, inner_sub_right, inner_smul_right]
  rw [tang, h, zero_smul, sub_zero]

open Classical in
theorem frame_project_sum (q : Config ι n) (x y : ι) (i : Fin n) :
    ∑ j, frame q (y, i) x j • frame q (x, j) =
      if x = y then frame q (y, i) else 0 := by
  rw [frame_sum]
  by_cases h : x = y
  · subst y
    simp only [frame, ambFrame, atSite, ContinuousLinearMap.single_apply, Pi.single_eq_same,
      ambient, proj_tang, ite_true]
  · simp [frame, ambFrame, tang, h]

variable [Fintype ι] in
theorem fderiv_frame_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (ι → Amb n) → E} (hf : ∀ q : Config ι n, f (ambient q) = 0)
    (q : Config ι n) (b : ι × Fin n) (hd : DifferentiableAt ℝ f (ambient q)) :
    fderiv ℝ f (ambient q) (frame q b) = 0 := by
  classical
  obtain ⟨x, i⟩ := b
  rw [frame_rotation, map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [map_smul]
  let A := coordinateRotation i j
  obtain ⟨g, -, hg0, -, hgd⟩ := RotationFlow.proof n A (coordinateRotation_skew i j)
  let Q (t : ℝ) := siteRot (fun y => if y = x then g t else LinearIsometryEquiv.refl ℝ _) q
  have h0 : ambient (Q 0) = ambient q := by
    funext y
    by_cases hy : y = x <;> simp [Q, ambient, siteRot, rotSpin, hy, hg0]
  have hcurve : HasDerivAt (fun t => ambient (Q t)) (siteGenerator x A (ambient q)) 0 := by
    apply hasDerivAt_pi.mpr
    intro y
    by_cases hy : y = x
    · subst y
      simpa [Q, ambient, siteRot, rotSpin, siteGenerator, hg0] using hgd 0 (q x : Amb n)
    · simpa [Q, ambient, siteRot, rotSpin, siteGenerator, hy, Pi.single_eq_of_ne] using
        hasDerivAt_const (0 : ℝ) (q y : Amb n)
  have hh := (h0.symm ▸ hd.hasFDerivAt : HasFDerivAt f (fderiv ℝ f (ambient q))
    (ambient (Q 0))).comp_hasDerivAt 0 hcurve
  have hz : (fun t => f (ambient (Q t))) = fun _ => 0 := funext fun t => hf (Q t)
  change HasDerivAt (fun t => f (ambient (Q t))) _ 0 at hh
  rw [hz] at hh
  rw [hh.unique (hasDerivAt_const 0 0), smul_zero]

end SigmaModel.Bg.Codifferential