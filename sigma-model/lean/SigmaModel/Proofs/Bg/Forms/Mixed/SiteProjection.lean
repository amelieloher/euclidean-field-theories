module

public import SigmaModel.Proofs.Bg.Forms.Codifferential.Frame
public import SigmaModel.Defs.FormCalc.Labels
import Mathlib.Analysis.Analytic.CPolynomial
import Mathlib.Analysis.Normed.Module.ContinuousInverse

/-!
Ambient representatives for the distinct-site anticommutator in
`Bg.MixedSmooth` (L5456–L5467).
-/

public section

open scoped InnerProductSpace
open ContinuousAlternatingMap ContinuousLinearMap

namespace SigmaModel.Bg.MixedSmooth

open FormCalc Codifferential

variable {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜] {n p : ℕ}

local notation "E" => (ι → Amb n)

private theorem smooth_comp_slots (a : Smooth 𝕜 ι n p) (L : E → E →L[ℝ] E)
    (hL : ContDiff ℝ (↑(⊤ : ℕ∞)) L) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (fun u => (a.toFun u).compContinuousLinearMap (L u)) := by
  let B := Module.finBasis ℝ E
  let C : (E [⋀^Fin p]→L[ℝ] 𝕜) →L[ℝ] ((Fin p → Fin (Module.finrank ℝ E)) → 𝕜) :=
    ContinuousLinearMap.pi fun I => ContinuousAlternatingMap.apply ℝ E 𝕜 (B ∘ I)
  have hC : Function.Injective C := by
    intro A A' h
    apply toContinuousMultilinearMap_injective
    apply ContinuousMultilinearMap.toMultilinearMap_injective
    apply Module.Basis.ext_multilinear (fun _ => B)
    intro I
    exact congrFun (show C A = C A' from h) I
  obtain ⟨D, hD⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional hC
  let M : (E [⋀^Fin p]→L[ℝ] 𝕜) →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin p => E) 𝕜 :=
    ContinuousAlternatingMap.toContinuousMultilinearMapCLM ℝ
  have hs : ContDiff ℝ (↑(⊤ : ℕ∞))
      (fun u => (M (a.toFun u)).compContinuousLinearMap (fun _ => L u)) :=
    (ContinuousMultilinearMap.analyticOnNhd_uncurry_compContinuousLinearMap
      (t := Set.univ)).contDiff.comp
      ((contDiff_pi.mpr fun _ : Fin p => hL).prodMk (M.contDiff.comp a.smooth))
  let T : ContinuousMultilinearMap ℝ (fun _ : Fin p => E) 𝕜 →L[ℝ]
      ((Fin p → Fin (Module.finrank ℝ E)) → 𝕜) :=
    ContinuousLinearMap.pi fun I => ContinuousMultilinearMap.apply ℝ (fun _ => E) 𝕜 (B ∘ I)
  have h : (fun u => D (T ((M (a.toFun u)).compContinuousLinearMap (fun _ => L u)))) =
      fun u => (a.toFun u).compContinuousLinearMap (L u) := by
    funext u
    change D (C ((a.toFun u).compContinuousLinearMap (L u))) = _
    exact hD _
  rw [← h]
  exact D.contDiff.comp (T.contDiff.comp hs)

private noncomputable def radial (x : ι) (u : E) : E := atSite x (u x)

private noncomputable def tangentAtSite (x : ι) (u : E) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E -
    ((innerSL ℝ (u x)).comp (ContinuousLinearMap.proj x)).smulRight (radial x u)

omit [Fintype ι] in
private theorem tangentAtSite_apply (x : ι) (u v : E) :
    tangentAtSite x u v = v - ⟪u x, v x⟫_ℝ • radial x u := rfl

private theorem smooth_tangentAtSite (x : ι) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (tangentAtSite (n := n) x) := by
  have h : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun u : E => innerSL ℝ (u x)) :=
    (innerSL ℝ : Amb n →L[ℝ] Amb n →L[ℝ] ℝ).contDiff.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => Amb n) x).contDiff
  have hc := h.clm_comp (contDiff_const (c := ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : ι => Amb n) x))
  have hR : ContDiff ℝ (↑(⊤ : ℕ∞)) (radial x : E → E) :=
    (atSite x).contDiff.comp (contDiff_apply ℝ (Amb n) x)
  exact contDiff_const.sub (hc.smulRight hR)

/-- Project only the arguments at site `x`, preserving the restriction of the form. -/
noncomputable def tangentRepresentative (x : ι) (a : Smooth 𝕜 ι n p) : Smooth 𝕜 ι n p :=
  ⟨fun u => (a.toFun u).compContinuousLinearMap (tangentAtSite x u),
    smooth_comp_slots a _ (smooth_tangentAtSite x)⟩

open Classical in
omit [Fintype ι] in
theorem siteInclusion_apply (x y : ι) (v : Amb n) :
    atSite x v y = (if y = x then v else 0 : Amb n) := by
  let S := ContinuousLinearMap.single ℝ (fun _ : ι => Amb n) x
  have hB (i : Fin n) : atSite x (basisVec i : Amb n) = S (basisVec i) := by
    have h := ambFrame_eq (x, i) (0 : E)
    simpa [ambFrame, tang, S, ContinuousLinearMap.single_apply] using h.symm
  have h : atSite x v = S v := by
    nth_rw 1 2 [← FormClasses.sum_smul_basisVec v]
    simp only [_root_.map_sum, map_smul, hB]
  rw [h]
  by_cases hy : y = x <;> simp [S, ContinuousLinearMap.single_apply, hy, Pi.single_eq_of_ne]

omit [Fintype ι] in
private theorem frame_orthogonal (q : Config ι n) (x : ι) (c : ι × Fin n) :
    ⟪(q x : Amb n), frame q c x⟫_ℝ = 0 := by
  classical
  rw [frame, ambFrame_eq, siteInclusion_apply]
  by_cases h : x = c.1
  · subst x
    simp only [ite_true, coord_apply, ambient, inner_sub_right, inner_smul_right]
    rw [FormClasses.inner_basisVec]
    simp
  · simp [h]

theorem tangentRepresentative_val (x : ι) (a : Smooth 𝕜 ι n p) :
    (tangentRepresentative x a).val = a.val := by
  funext q I
  change a.toFun (ambient q) (fun k => tangentAtSite x (ambient q) (frame q (I k))) = _
  have h (k : Fin p) : tangentAtSite x (ambient q) (frame q (I k)) = frame q (I k) := by
    rw [tangentAtSite_apply]
    change frame q (I k) - ⟪(q x : Amb n), frame q (I k) x⟫_ℝ • _ = _
    rw [frame_orthogonal, zero_smul, sub_zero]
  simp only [h]
  rfl

/-- The form vanishes whenever it is given a radial argument at the specified site. -/
@[expose] def RadialVanishing (x : ι) (a : Smooth 𝕜 ι n p) : Prop :=
  ∀ (u : E), ⟪u x, u x⟫_ℝ = 1 →
    ∀ (v : Fin p → E) (k : Fin p), v k = atSite x (u x) → a.toFun u v = 0

theorem tangentRepresentative_radial (x : ι) (a : Smooth 𝕜 ι n p) :
    RadialVanishing x (tangentRepresentative x a) := by
  intro u hu v k hk
  have hz : tangentAtSite x u (radial x u) = 0 := by
    rw [tangentAtSite_apply, show radial x u x = u x by
      simp [radial, siteInclusion_apply], hu, one_smul, sub_self]
  apply (a.toFun u).toAlternatingMap.toMultilinearMap.map_coord_zero k
  change tangentAtSite x u (v k) = 0
  rw [hk]
  exact hz

omit [Fintype ι] in
theorem speedMap_site_zero (x y : ι) (hxy : x ≠ y) (v : Amb n) :
    speedMap (siteSpeed y) (atSite x v) = 0 := by
  classical
  funext z
  by_cases hz : z = y
  · subst z
    simp [speedMap, siteInclusion_apply, hxy.symm]
  · simp [speedMap, siteSpeed, hz]

omit [Fintype ι] in
theorem speedMap_site_apply (x y : ι) (hxy : x ≠ y) (v : E) :
    speedMap (siteSpeed y) v x = 0 := by
  classical
  simp [speedMap, siteSpeed, hxy]

private theorem radial_deriv {x : ι} {a : Smooth 𝕜 ι n p} (ha : RadialVanishing x a)
    {u : E} (hu : ⟪u x, u x⟫_ℝ = 1) (d : E) (hd : d x = 0)
    (v : Fin p → E) (k : Fin p) (hk : v k = atSite x (u x)) :
    fderiv ℝ a.toFun u d v = 0 := by
  let C := ContinuousAlternatingMap.apply ℝ E 𝕜 v
  let g (t : ℝ) := u + t • d
  have hg : HasDerivAt g d 0 := by
    simpa only [g, id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add u
  have hg0 : g 0 = u := by simp [g]
  have hz (t : ℝ) : g t x = u x := by simp [g, hd]
  have hzero : (C ∘ a.toFun) ∘ g = fun _ => 0 := by
    funext t
    exact ha (g t) (by rw [hz]; exact hu) v k (by rw [hz]; exact hk)
  have hF := C.hasFDerivAt.comp u (a.smooth.differentiable (by simp) u).hasFDerivAt
  have h := (hg0.symm ▸ hF :
    HasFDerivAt (C ∘ a.toFun) (C.comp (fderiv ℝ a.toFun u)) (g 0)).comp_hasDerivAt 0 hg
  rw [hzero] at h
  exact h.unique (hasDerivAt_const 0 0)

theorem radial_exterior {x y : ι} (hxy : x ≠ y) {a : Smooth 𝕜 ι n p}
    (ha : RadialVanishing x a) : RadialVanishing x (a.d (siteSpeed y)) := by
  intro u hu v k hk
  simp only [Smooth.d, alternatizeUncurryFin_apply, ContinuousLinearMap.comp_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  by_cases hl : k = l
  · subst l
    rw [hk, speedMap_site_zero x y hxy, _root_.map_zero]
    simp
  · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hl
    rw [radial_deriv ha hu _ (speedMap_site_apply x y hxy _) (l.removeNth v) j
      (by simpa only [Fin.removeNth, hj] using hk), smul_zero]

end SigmaModel.Bg.MixedSmooth


