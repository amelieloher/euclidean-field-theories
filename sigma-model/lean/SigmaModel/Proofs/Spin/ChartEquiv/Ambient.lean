module

public import SigmaModel.Statements.Spin.Chart
import SigmaModel.Proofs.Bg.Gauss.Measure.Affine
import Mathlib.Analysis.Matrix.Order

/-!
# Ambient and tangent chart laws

`SpinAmbientChartEquiv` for the projected chart coordinates and normalized
Gaussian tilt at L3293–L3302.
-/

public section

open Matrix MeasureTheory ProbabilityTheory
open scoped Kronecker Matrix RealInnerProductSpace

namespace SigmaModel
namespace SpinAmbientChartEquiv

noncomputable section

private def tangentMatrix {X I : Type} [DecidableEq X] [Fintype I] {n : ℕ}
    {e : Sph n} (E : OrthonormalBasis I ℝ (Bg.SpinTangent e)) :
    Matrix (X × I) (X × Fin n) ℝ :=
  fun i j => if i.1 = j.1 then (E i.2 : Amb n) j.2 else 0

private theorem tangentMatrix_mulVec {X I : Type} [Fintype X] [DecidableEq X]
    [Fintype I] {n : ℕ} {e : Sph n} (E : OrthonormalBasis I ℝ (Bg.SpinTangent e))
    (z : X × Fin n → ℝ) (x : X) (i : I) :
    (tangentMatrix E *ᵥ z) (x, i) =
      ⟪(E i : Amb n), (WithLp.toLp 2 fun j => z (x, j) : Amb n)⟫ := by
  rw [mulVec, dotProduct, Fintype.sum_prod_type, PiLp.inner_apply]
  simp [tangentMatrix, RCLike.inner_apply, mul_comm]

private theorem project_coordinates {X I : Type} [Fintype X] [DecidableEq X]
    [Fintype I] {n : ℕ} {e : Sph n} (E : OrthonormalBasis I ℝ (Bg.SpinTangent e))
    (z : X × Fin n → ℝ) (x : X) (i : I) :
    E.repr (spinChartProject e z x) i = (tangentMatrix E *ᵥ z) (x, i) := by
  rw [OrthonormalBasis.repr_apply_apply, Submodule.coe_inner, tangentMatrix_mulVec]
  change ⟪(E i : Amb n), Bg.spinProj e (WithLp.toLp 2 fun j => z (x, j))⟫ = _
  have h := Submodule.mem_orthogonal_singleton_iff_inner_right.mp (E i).property
  rw [Bg.spinProj, inner_sub_right, real_inner_smul_right,
    show ⟪(E i : Amb n), (e : Amb n)⟫ = 0 from (real_inner_comm _ _).trans h,
    mul_zero, sub_zero]

private theorem tangentMatrix_mean {X I : Type} [Fintype X] [DecidableEq X]
    [Fintype I] {n : ℕ} {e : Sph n} (E : OrthonormalBasis I ℝ (Bg.SpinTangent e))
    (m : X → Bg.SpinTangent e) :
    tangentMatrix E *ᵥ (fun j => (m j.1 : Amb n) j.2) = fun i => E.repr (m i.1) i.2 := by
  funext ⟨x, i⟩
  rw [tangentMatrix_mulVec, OrthonormalBasis.repr_apply_apply, Submodule.coe_inner]

private theorem siteCovariance_kronecker {X J : Type} [DecidableEq J]
    (C : Matrix X X ℝ) :
    Matrix.of (fun i j : X × J => if i.2 = j.2 then C i.1 j.1 else 0) =
      C ⊗ₖ (1 : Matrix J J ℝ) := by
  ext ⟨x, i⟩ ⟨y, j⟩
  simp [Matrix.one_apply, mul_ite]

private theorem tangentMatrix_covariance {X I : Type} [Fintype X] [DecidableEq X]
    [Fintype I] [DecidableEq I] {n : ℕ} {e : Sph n}
    (E : OrthonormalBasis I ℝ (Bg.SpinTangent e)) (C : Matrix X X ℝ) :
    tangentMatrix E * spinCovCoords n C * (tangentMatrix E)ᵀ =
      Matrix.of (fun i j : X × I => if i.2 = j.2 then C i.1 j.1 else 0) := by
  let B : Matrix I (Fin n) ℝ := fun i j => (E i : Amb n) j
  have hB : B * Bᵀ = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply, ← E.inner_eq_ite]
    change (∑ k, (E i : Amb n) k * (E j : Amb n) k) = ⟪E i, E j⟫
    simp [Submodule.coe_inner, PiLp.inner_apply, RCLike.inner_apply, mul_comm]
  have hA : tangentMatrix E = (1 : Matrix X X ℝ) ⊗ₖ B := by
    ext ⟨x, i⟩ ⟨y, j⟩
    rw [kronecker_apply]
    simp [tangentMatrix, B, Matrix.one_apply, ite_mul]
  have hAt : (tangentMatrix E)ᵀ = (1 : Matrix X X ℝ) ⊗ₖ Bᵀ := by
    rw [hA]
    change (kroneckerMap (· * ·) (1 : Matrix X X ℝ) B)ᵀ = kroneckerMap (· * ·) 1 Bᵀ
    rw [← kroneckerMap_transpose, transpose_one]
  rw [hAt, hA, show spinCovCoords n C = _ from siteCovariance_kronecker C]
  rw [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  calc
    _ = (C * 1) ⊗ₖ (B * Bᵀ) := (mul_kronecker_mul C 1 B Bᵀ).symm
    _ = C ⊗ₖ (1 : Matrix I I ℝ) := by rw [Matrix.mul_one, hB]
    _ = Matrix.of (fun i j : X × I => if i.2 = j.2 then C i.1 j.1 else 0) :=
      (siteCovariance_kronecker C).symm

private theorem measurable_mulVec {J K : Type} [Fintype J] (A : Matrix K J ℝ) :
    Measurable (fun z : J → ℝ => A *ᵥ z) := by
  unfold Matrix.mulVec dotProduct
  fun_prop

private theorem gaussianCoords_map_mulVec {J K : Type} [Fintype J] [DecidableEq J]
    [Fintype K] [DecidableEq K] (m : J → ℝ) (S : Matrix J J ℝ)
    (A : Matrix K J ℝ) (hS : S.PosSemidef) :
    (Bg.gaussianCoords m S).map (fun z => A *ᵥ z) =
      Bg.gaussianCoords (A *ᵥ m) (A * S * Aᵀ) := by
  let L := (Matrix.toEuclideanLin (𝕜 := ℝ) A).toContinuousLinearMap
  have h := Bg.GaussianAffineImage.proof (WithLp.toLp 2 m) 0 S A hS
  change (multivariateGaussian (WithLp.toLp 2 m) S).map (fun z => 0 + L z) =
    multivariateGaussian (0 + L (WithLp.toLp 2 m)) (A * S * Aᵀ) at h
  simp only [zero_add] at h
  have hJ : Measurable (WithLp.ofLp : EuclideanSpace ℝ J → J → ℝ) := by fun_prop
  have hK : Measurable (WithLp.ofLp : EuclideanSpace ℝ K → K → ℝ) := by fun_prop
  unfold Bg.gaussianCoords
  rw [Measure.map_map (measurable_mulVec A) hJ]
  change (multivariateGaussian (WithLp.toLp 2 m) S).map (WithLp.ofLp ∘ L) = _
  rw [← Measure.map_map hK L.continuous.measurable, h]
  rfl

private theorem project_eq_synthesis {X I : Type} [Fintype X] [DecidableEq X]
    [Fintype I] {n : ℕ} {e : Sph n} (E : OrthonormalBasis I ℝ (Bg.SpinTangent e)) :
    spinChartProject (X := X) e =
      (fun (z : X × I → ℝ) x => ∑ j, z (x, j) • E j) ∘
        (fun z => tangentMatrix E *ᵥ z) := by
  funext z x
  change spinChartProject e z x = ∑ j, (tangentMatrix E *ᵥ z) (x, j) • E j
  simpa only [project_coordinates] using (E.sum_repr (spinChartProject e z x)).symm

private theorem map_tilted_pullback {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) {R : A → B} (hR : Measurable R) {V : B → ℝ} (hV : Measurable V) :
    (μ.tilted (V ∘ R)).map R = (μ.map R).tilted V := by
  ext s hs
  rw [Measure.map_apply hR hs, tilted_apply' _ _ (hR hs), tilted_apply' _ _ hs,
    integral_map hR.aemeasurable hV.exp.aestronglyMeasurable]
  rw [setLIntegral_map hs (by fun_prop) hR]
  rfl

private theorem chartLaw_probability {J : Type} [Fintype J] [DecidableEq J]
    (P : Matrix J J ℝ) (m : J → ℝ) {W : (J → ℝ) → ℝ} (hW : Measurable W)
    (A : ℝ) (hA : ∀ z, |W z| ≤ A) : IsProbabilityMeasure (spinChartLaw P m W) := by
  let : IsProbabilityMeasure (Bg.gaussianCoords m P) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  apply isProbabilityMeasure_tilted
  refine Integrable.of_bound hW.neg.exp.aestronglyMeasurable (Real.exp A) ?_
  exact ae_of_all _ fun z => by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr ((neg_le_abs _).trans (hA z))

end

end SpinAmbientChartEquiv

open SpinAmbientChartEquiv in
theorem SpinAmbientChartEquiv.proof : SpinAmbientChartEquiv.Stmt := by
  intro X I _ _ _ _ n e E C m W hC hW hbounded m₁ m₂ P₂ R₁ R₂ μ₁ μ₂
  obtain ⟨A, _, hA⟩ := hbounded
  let f : (X × Fin n → ℝ) → (X × I → ℝ) := fun z => tangentMatrix E *ᵥ z
  have hf : Measurable f := measurable_mulVec _
  have hR₂ : Measurable R₂ := by
    dsimp only [R₂]
    fun_prop
  have hproj : R₁ = R₂ ∘ f := project_eq_synthesis E
  have hR₁ : Measurable R₁ := hproj.symm ▸ hR₂.comp hf
  have hS : (spinCovCoords n C).PosSemidef := by
    rw [show spinCovCoords n C = _ from siteCovariance_kronecker C]
    exact hC.posSemidef.kronecker PosSemidef.one
  let ν₁ := Bg.gaussianCoords m₁ (spinCovCoords n C)
  let ν₂ := Bg.gaussianCoords m₂ P₂
  have himage : ν₁.map f = ν₂ := by
    dsimp only [ν₁, ν₂, f]
    rw [gaussianCoords_map_mulVec _ _ _ hS]
    change Bg.gaussianCoords (tangentMatrix E *ᵥ (fun j => (m j.1 : Amb n) j.2)) _ = _
    rw [tangentMatrix_mean E m, tangentMatrix_covariance E C]
    rfl
  have hbase : ν₁.map R₁ = ν₂.map R₂ := by
    rw [hproj, ← Measure.map_map hR₂ hf, himage]
  refine ⟨hR₁, hR₂, chartLaw_probability _ _ (hW.comp hR₁) A (fun z => hA (R₁ z)),
    chartLaw_probability _ _ (hW.comp hR₂) A (fun z => hA (R₂ z)), ?_⟩
  change (ν₁.tilted ((-W) ∘ R₁)).map R₁ =
    (ν₂.tilted ((-W) ∘ R₂)).map R₂
  rw [map_tilted_pullback ν₁ hR₁ hW.neg, map_tilted_pullback ν₂ hR₂ hW.neg, hbase]

end SigmaModel
