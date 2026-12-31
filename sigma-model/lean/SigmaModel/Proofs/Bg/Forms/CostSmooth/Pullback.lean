module

public import SigmaModel.Proofs.Bg.Forms.CostSmooth.Basis
public import SigmaModel.Proofs.Bg.Forms.CostSmooth.Smooth

/-! Orthogonal covariance of the smooth one-form tests in CostSmooth (L5869). -/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.Bg.CostSmooth

variable {ι : Type} [Fintype ι] {n : ℕ}

@[expose] noncomputable def ambientRotation (g : Amb n ≃ₗᵢ[ℝ] Amb n) :
    (ι → Amb n) →L[ℝ] (ι → Amb n) :=
  ContinuousLinearMap.pi fun x =>
    g.toContinuousLinearEquiv.toContinuousLinearMap.comp (ContinuousLinearMap.proj x)

omit [Fintype ι] in
@[simp] theorem ambientRotation_apply (g : Amb n ≃ₗᵢ[ℝ] Amb n) (u : ι → Amb n) (x : ι) :
    ambientRotation g u x = g (u x) := rfl

noncomputable def pullTest (g : Amb n ≃ₗᵢ[ℝ] Amb n) (a : SmoothForm ι n) : SmoothForm ι n where
  toFun u := ambientRotation g.symm (a.toFun (ambientRotation g u))
  smooth := (ambientRotation g.symm).contDiff.comp (a.smooth.comp (ambientRotation g).contDiff)

private theorem pullTest_deriv (g : Amb n ≃ₗᵢ[ℝ] Amb n) (a : SmoothForm ι n)
    (u v : ι → Amb n) (x : ι) :
    fderiv ℝ (pullTest g a).toFun u v x =
      g.symm (fderiv ℝ a.toFun (ambientRotation g u) (ambientRotation g v) x) := by
  have hd := ((ambientRotation g.symm).hasFDerivAt.comp u
    (((a.smooth.differentiable (by simp) (ambientRotation g u)).hasFDerivAt).comp u
      (ambientRotation g).hasFDerivAt)).fderiv
  exact congrArg (fun L : (ι → Amb n) →L[ℝ] (ι → Amb n) => L v x) hd

theorem tang_rotate (g : Amb n ≃ₗᵢ[ℝ] Amb n) (e v : Amb n) :
    g (tang e v) = tang (g e) (g v) := by
  simp [tang, LinearIsometryEquiv.inner_map_map]

theorem pullTest_val (g : Amb n ≃ₗᵢ[ℝ] Amb n) (a : SmoothForm ι n)
    (q : Config ι n) (x : ι) :
    (pullTest g a).val q x = g.symm (a.val (rotConfig g q) x) := by
  apply g.injective
  simp only [SmoothForm.val, pullTest, ambientRotation_apply, LinearIsometryEquiv.apply_symm_apply,
    tang_rotate]
  rfl

private noncomputable def tangentMap (e : Amb n) : Amb n →L[ℝ] Amb n :=
  ContinuousLinearMap.id ℝ _ - (innerSL ℝ e).smulRight e

private theorem tangentMap_apply (e v : Amb n) : tangentMap e v = tang e v := rfl

open Classical in
private noncomputable def siteTangent (q : Config ι n) (x : ι) :
    Amb n →L[ℝ] (ι → Amb n) :=
  (ContinuousLinearMap.single ℝ (fun _ : ι => Amb n) x).comp (tangentMap (q x))

omit [Fintype ι] in
open Classical in
private theorem siteTangent_apply (q : Config ι n) (x : ι) (v : Amb n) :
    siteTangent q x v = Pi.single x (tang (q x) v) := rfl

omit [Fintype ι] in
private theorem siteTangent_rotate (g : Amb n ≃ₗᵢ[ℝ] Amb n)
    (q : Config ι n) (x : ι) (v : Amb n) :
    ambientRotation g (siteTangent q x v) = siteTangent (rotConfig g q) x (g v) := by
  classical
  funext y
  rw [ambientRotation_apply, siteTangent_apply, siteTangent_apply]
  by_cases h : y = x
  · subst y
    simp only [Pi.single_eq_same, tang_rotate]
    rfl
  · simp [Pi.single_eq_of_ne h]

private noncomputable def exteriorBilin (a : SmoothForm ι n) (q : Config ι n)
    (x y : ι) : Amb n →ₗ[ℝ] Amb n →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun v z =>
    inner ℝ (fderiv ℝ a.toFun (ambient q) (siteTangent q x v) y) (tangentMap (q y) z) -
      inner ℝ (fderiv ℝ a.toFun (ambient q) (siteTangent q y z) x) (tangentMap (q x) v))
    (by intros; simp only [map_add, Pi.add_apply, inner_add_left, inner_add_right]; ring)
    (by intros; simp only [map_smul, Pi.smul_apply, real_inner_smul_left,
        real_inner_smul_right, smul_eq_mul]; ring)
    (by intros; simp only [map_add, Pi.add_apply, inner_add_left, inner_add_right]; ring)
    (by intros; simp only [map_smul, Pi.smul_apply, real_inner_smul_left,
        real_inner_smul_right, smul_eq_mul]; ring)

private theorem exteriorBilin_apply (a : SmoothForm ι n) (q : Config ι n) (x y : ι)
    (v z : Amb n) :
    exteriorBilin a q x y v z =
      inner ℝ (fderiv ℝ a.toFun (ambient q) (siteTangent q x v) y) (tangentMap (q y) z) -
      inner ℝ (fderiv ℝ a.toFun (ambient q) (siteTangent q y z) x) (tangentMap (q x) v) := rfl

private theorem ext_eq_bilin (a : SmoothForm ι n) (q : Config ι n) (x y : ι)
    (i j : Fin n) :
    a.ext q x y i j = exteriorBilin a q x y (basisVec i) (basisVec j) := by
  classical
  rw [exteriorBilin_apply, siteTangent_apply, siteTangent_apply, tangentMap_apply, tangentMap_apply]
  rfl

private theorem pullTest_bilin (g : Amb n ≃ₗᵢ[ℝ] Amb n) (a : SmoothForm ι n)
    (q : Config ι n) (x y : ι) (v z : Amb n) :
    exteriorBilin (pullTest g a) q x y v z =
      exteriorBilin a (rotConfig g q) x y (g v) (g z) := by
  simp only [exteriorBilin_apply, pullTest_deriv, siteTangent_rotate, tangentMap_apply]
  have h (u t : Amb n) : inner ℝ (g.symm u) t = inner ℝ u (g t) := by
    rw [← g.inner_map_map (g.symm u) t, g.apply_symm_apply]
  rw [h, h, tang_rotate, tang_rotate]
  rfl

theorem pullTest_ext_sq (g : Amb n ≃ₗᵢ[ℝ] Amb n) (a : SmoothForm ι n)
    (q : Config ι n) (x y : ι) :
    (∑ i, ∑ j, (pullTest g a).ext q x y i j ^ 2) =
      ∑ i, ∑ j, a.ext (rotConfig g q) x y i j ^ 2 := by
  simp only [ext_eq_bilin, pullTest_bilin]
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have h := sum_norm_sq_bilinear (exteriorBilin a (rotConfig g q) x y) (b.map g) b
  simpa [b, basisVec, Real.norm_eq_abs, sq_abs] using h

theorem pullTest_surjective (g : Amb n ≃ₗᵢ[ℝ] Amb n) :
    Function.Surjective (pullTest (ι := ι) g) := by
  intro a
  refine ⟨pullTest g.symm a, ?_⟩
  have h : (pullTest g (pullTest g.symm a)).toFun = a.toFun := by
    funext u x
    have he : ambientRotation g.symm (ambientRotation g u) = u := by
      funext y
      simp
    simp only [pullTest, he, ambientRotation_apply, LinearIsometryEquiv.symm_symm,
      LinearIsometryEquiv.symm_apply_apply]
  generalize pullTest g (pullTest g.symm a) = b at h ⊢
  cases a
  cases b
  cases h
  rfl

end SigmaModel.Bg.CostSmooth
