module

public import SigmaModel.Statements.Bg.Sphere.RotationGroup
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# RotationGroupSection (L4407–4418)

The plane rotation is the product of the reflections with normals `e` and `e + v`.
-/

public section

open scoped Matrix.Norms.Elementwise

namespace SigmaModel.Bg

noncomputable section

private abbrev smoothOrder : WithTop ℕ∞ := (⊤ : ℕ∞)

private def normalReflection {n : ℕ} (w : Amb n) : Amb n ≃ₗᵢ[ℝ] Amb n :=
  ((ℝ ∙ w)ᗮ).reflection

private def reflectionFormula {n : ℕ} (w : Amb n) : Amb n →L[ℝ] Amb n :=
  ContinuousLinearMap.id ℝ (Amb n) - (2 / inner ℝ w w) • (innerSL ℝ w).smulRight w

private theorem reflectionFormula_eq {n : ℕ} (w x : Amb n) :
    reflectionFormula w x = normalReflection w x := by
  rw [normalReflection, Submodule.reflection_orthogonal_apply,
    Submodule.reflection_singleton_apply]
  simp only [reflectionFormula, sub_apply,
    ContinuousLinearMap.id_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_self_eq_norm_sq_to_K,
    smul_smul, neg_sub]
  congr 1
  rw [div_mul_eq_mul_div, two_smul ℕ, ← two_smul ℝ, smul_smul, mul_div_assoc]

private theorem reflectionSmooth {n : ℕ} :
    ContDiffOn ℝ smoothOrder (reflectionFormula (n := n)) {w | w ≠ 0} := by
  have hinner : ContDiff ℝ smoothOrder (fun w : Amb n => inner ℝ w w) :=
    ContDiff.inner ℝ contDiff_id contDiff_id
  have hdiv : ContDiffOn ℝ smoothOrder (fun w : Amb n => 2 / inner ℝ w w) {w | w ≠ 0} :=
    contDiffOn_const.div hinner.contDiffOn fun w hw => by
      simpa [inner_self_eq_norm_sq_to_K] using hw
  have hr : ContDiff ℝ smoothOrder (fun w : Amb n => (innerSL ℝ w).smulRight w) :=
    (innerSL ℝ (E := Amb n)).contDiff.smulRight contDiff_id
  exact contDiffOn_const.sub (hdiv.smul hr.contDiffOn)

private theorem reflectionDet {n : ℕ} {w : Amb n} (hw : w ≠ 0) :
    LinearMap.det (normalReflection w).toLinearMap = -1 := by
  rw [normalReflection, Submodule.det_reflection, Submodule.orthogonal_orthogonal,
    finrank_span_singleton hw, pow_one]

private theorem matrixOfIsometry_mem {n : ℕ} (g : Amb n ≃ₗᵢ[ℝ] Amb n)
    (hg : LinearMap.det g.toLinearMap = 1) :
    Matrix.toEuclideanLin.symm g.toLinearMap ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ := by
  let M := Matrix.toEuclideanLin.symm g.toLinearMap
  have hM : Matrix.toEuclideanLin M = g.toLinearMap := LinearEquiv.apply_symm_apply _ _
  rw [Matrix.mem_specialOrthogonalGroup_iff]
  constructor
  · change M ∈ Matrix.unitaryGroup (Fin n) ℝ
    rw [Matrix.mem_unitaryGroup_iff']
    apply Matrix.toEuclideanLin.injective
    rw [Matrix.toLpLin_mul 2 2 2, Matrix.toLpLin_one]
    change Matrix.toEuclideanLin M.conjTranspose ∘ₗ Matrix.toEuclideanLin M = LinearMap.id
    rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hM,
      g.adjoint_toLinearMap_eq_symm]
    exact LinearMap.ext g.symm_apply_apply
  · rw [← hg, ← hM, Matrix.toEuclideanLin_eq_toLin_orthonormal,
      ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis]
    simp

private theorem reflectionSendsPole {n : ℕ} (e v : Sph n)
    (hv : -1 < inner ℝ (e : Amb n) (v : Amb n)) :
    normalReflection ((e : Amb n) + (v : Amb n)) (-(e : Amb n)) = (v : Amb n) := by
  have he : ‖(e : Amb n)‖ = 1 := by simp
  have hn : ‖(v : Amb n)‖ = 1 := by simp
  let a : Amb n := e
  let b : Amb n := v
  change normalReflection (a + b) (-a) = b
  have haa : inner ℝ a a = 1 := by simp [a, inner_self_eq_norm_sq_to_K, he]
  have hbb : inner ℝ b b = 1 := by simp [b, inner_self_eq_norm_sq_to_K, hn]
  have hab : 0 < 1 + inner ℝ a b := by linarith [hv]
  have hd : inner ℝ (a + b) (a + b) = 2 * (1 + inner ℝ a b) := by
    simp only [inner_add_left, inner_add_right, haa, hbb, real_inner_comm b a]
    ring
  have hc : (2 / inner ℝ (a + b) (a + b)) * inner ℝ (a + b) (-a) = -1 := by
    rw [hd, inner_neg_right, inner_add_left, haa, real_inner_comm b a]
    have hden : 1 + inner ℝ b a ≠ 0 := by simpa [real_inner_comm b a] using hab.ne'
    field_simp
  rw [← reflectionFormula_eq]
  simp only [reflectionFormula, sub_apply, ContinuousLinearMap.id_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_smul, hc]
  simp

theorem RotationGroupSection.proof : RotationGroupSection.Stmt := by
  intro n e
  let a : Amb n := e
  let U : Set (Amb n) := {v | -1 < inner ℝ a v}
  let toMatrix : (Amb n →L[ℝ] Amb n) ≃L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    (LinearMap.toContinuousLinearMap.symm.trans Matrix.toEuclideanLin.symm).toContinuousLinearEquiv
  let S (v : Amb n) := toMatrix ((reflectionFormula (a + v)).comp (reflectionFormula a))
  have ha : ‖a‖ = 1 := by simp [a]
  have ha₀ : a ≠ 0 := by intro he; simp [he] at ha
  have haa : inner ℝ a a = 1 := by simp [inner_self_eq_norm_sq_to_K, ha]
  have hne (v : Amb n) (hv : v ∈ U) : a + v ≠ 0 := by
    intro hz
    have h := congrArg (inner ℝ a) hz
    simp only [inner_add_right, inner_zero_right, haa] at h
    change -1 < inner ℝ a v at hv
    linarith
  have hS (v : Amb n) : S v =
      Matrix.toEuclideanLin.symm ((normalReflection a).trans
        (normalReflection (a + v))).toLinearMap := by
    apply Matrix.toEuclideanLin.injective
    have ht (F : Amb n →L[ℝ] Amb n) :
        Matrix.toEuclideanLin (toMatrix F) = F.toLinearMap := by
      exact Matrix.toEuclideanLin.apply_symm_apply F.toLinearMap
    change Matrix.toEuclideanLin
      (toMatrix ((reflectionFormula (a + v)).comp (reflectionFormula a))) = _
    rw [ht, LinearEquiv.apply_symm_apply]
    apply LinearMap.ext
    intro x
    change reflectionFormula (a + v) (reflectionFormula a x) =
      normalReflection (a + v) (normalReflection a x)
    rw [reflectionFormula_eq, reflectionFormula_eq]
  refine ⟨S, ?_, ?_, ?_⟩
  · have hsum : ContDiff ℝ smoothOrder (fun v : Amb n => a + v) := contDiff_const.add contDiff_id
    have hrf := reflectionSmooth.comp hsum.contDiffOn hne
    exact toMatrix.contDiff.comp_contDiffOn (hrf.clm_comp contDiffOn_const)
  · rw [hS]
    apply Matrix.toEuclideanLin.injective
    rw [LinearEquiv.apply_symm_apply, Matrix.toLpLin_one, ← two_smul ℝ a]
    have hs : ℝ ∙ ((2 : ℝ) • a) = ℝ ∙ a :=
      Submodule.span_singleton_smul_eq (by norm_num : IsUnit (2 : ℝ)) _
    simp only [normalReflection, hs]
    exact LinearMap.ext ((ℝ ∙ a)ᗮ.reflection_involutive)
  · intro v hv
    rw [hS]
    let g := (normalReflection a).trans (normalReflection (a + (v : Amb n)))
    refine ⟨matrixOfIsometry_mem g ?_, ?_⟩
    · change LinearMap.det ((normalReflection (a + (v : Amb n))).toLinearMap ∘ₗ
        (normalReflection a).toLinearMap) = 1
      rw [LinearMap.det_comp, reflectionDet (hne v hv), reflectionDet ha₀]
      norm_num
    · rw [LinearEquiv.apply_symm_apply]
      change normalReflection (a + (v : Amb n)) (normalReflection a a) = (v : Amb n)
      have hneg : normalReflection a a = -a :=
        Submodule.reflection_orthogonalComplement_singleton_eq_neg a
      rw [hneg]
      exact reflectionSendsPole e v hv

end

end SigmaModel.Bg
