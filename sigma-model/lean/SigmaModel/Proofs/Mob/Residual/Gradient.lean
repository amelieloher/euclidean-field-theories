module

public import SigmaModel.Defs.Mob.Residual
public import SigmaModel.Proofs.Bg.Forms.Classes.SmoothFormClass
public import SigmaModel.Proofs.Bg.Forms.Classes.FieldClass
public import SigmaModel.Proofs.Bg.Forms.Links.LinkFields
public import SigmaModel.Proofs.Bg.Forms.Penalty.LinkCosts
public import SigmaModel.Proofs.Bg.Sphere.Rotations.Flow
public import SigmaModel.Proofs.Obs.Jets.RotationDerivOfSpinJet

/-!
# Gradient tests for L5364–L5367
Smooth real gradients are in the kernel of the exterior derivative.
The rotation pairing follows from equivariance.
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.MobResidualProof

open FormCalc Bg

noncomputable section

variable {ι : Type} [Fintype ι] {n : ℕ}

/-- Components of the spherical gradient of a smooth real ambient function. -/
@[expose] def gradArray (F : (ι → Amb n) → ℝ) (q : Config ι n) (I : Idx ι n 1) : ℝ :=
  fderiv ℝ F (ambient q) (frame q (I 0))

private def scalarForm (F : (ι → Amb n) → ℝ) (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) F) :
    Smooth ℝ ι n 0 :=
  let e := ContinuousAlternatingMap.constOfIsEmptyLIE ℝ (ι → Amb n) ℝ (Fin 0)
  ⟨e ∘ F, e.toContinuousLinearEquiv.contDiff.comp hf⟩

private theorem scalar_ext (F : (ι → Amb n) → ℝ) (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) F) :
    (scalarForm F hf).ext (fun _ => 1) = gradArray F := by
  let e := ContinuousAlternatingMap.constOfIsEmptyLIE ℝ (ι → Amb n) ℝ (Fin 0)
  funext q I
  have hd := (e.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp (ambient q)
    (hf.differentiable (by simp) _).hasFDerivAt).fderiv
  change fderiv ℝ (scalarForm F hf).toFun (ambient q) = _ at hd
  unfold Smooth.ext
  rw [hd, Fin.sum_univ_one]
  simp [gradArray, e]

/-- The class of a smooth gradient is represented by its components and is closed. -/
theorem gradient_closed (ν : Measure (Config ι n)) [IsFiniteMeasure ν]
    (F : (ι → Amb n) → ℝ) (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) F) :
    IsClass (cls ν (gradArray F)) (gradArray F) ∧
      WithLp.toLp 2 (cls ν (gradArray F), 0) ∈ extGraph ℝ ν (fun _ => 1) 1 := by
  let a := scalarForm F hf
  let d := a.d (fun _ => 1)
  have hd : d.val = gradArray F := (a.val_d _).trans (scalar_ext F hf)
  have he : d.ext (fun _ => 1) = 0 := a.ext_d _
  obtain ⟨hv, _, hgraph⟩ := (SmoothFormClass.proof ℝ ι n 1 d (fun _ => 1)).2.2 ν
  rw [hd] at hv hgraph
  rw [he] at hgraph
  have hz : cls ν (0 : Config ι n → Idx ι n 2 → ℝ) = 0 := by
    have h : (fun q : Config ι n => arr (𝕜 := ℝ) (p := 2)
        ((0 : Config ι n → Idx ι n 2 → ℝ) q)) = 0 := by
      funext q
      ext I
      simp [arr]
    unfold cls
    rw [h]
    simp
  rw [hz] at hgraph
  exact ⟨hv, hgraph⟩

/-- The degree-one class inner product is the integral of the component pairing. -/
theorem one_class_inner {ν : Measure (Config ι n)}
    {U V : FormSp ℝ ν 1} {u v : Config ι n → Idx ι n 1 → ℝ}
    (hu : IsClass U u) (hv : IsClass V v) :
    ⟪U, V⟫_ℝ = ∫ q, ∑ I, u q I * v q I ∂ν := by
  simpa using ((FieldClass.proof ℝ ι n 1 ν).2.1 U V u v hu hv).2

/-- Directional differentiation of a rotation-equivariant map along a diagonal
skew rotation. -/
theorem equivariant_derivative (y : (ι → Amb n) → Amb n)
    (hy : ContDiff ℝ (↑(⊤ : ℕ∞)) y)
    (he : ∀ (g : Amb n ≃ₗᵢ[ℝ] Amb n) (q : Config ι n),
      y (ambient (rotConfig g q)) = g (y (ambient q)))
    (A : Amb n →L[ℝ] Amb n) (hA : SpinSkew A) (q : Config ι n) :
    fderiv ℝ y (ambient q) (fun x => A (q x : Amb n)) = A (y (ambient q)) := by
  let g := rotationExpIso A hA
  let γ := fun s : ℝ => ambient (rotConfig (g s) q)
  have hγ : γ 0 = ambient q := by
    funext x
    change NormedSpace.exp ((0 : ℝ) • A) (q x : Amb n) = _
    rw [rotationExp_zero]
    rfl
  have hd : HasDerivAt γ (fun x => A (q x : Amb n)) 0 := by
    apply hasDerivAt_pi.mpr
    intro x
    change HasDerivAt (fun s : ℝ => NormedSpace.exp (s • A) (q x : Amb n)) _ 0
    simpa only [rotationExp_zero, one_apply_eq_self] using
      hasDerivAt_rotationExp_apply A 0 (q x : Amb n)
  have h₁ := (hy.differentiable (by simp) (γ 0)).hasFDerivAt.comp_hasDerivAt 0 hd
  rw [hγ] at h₁
  have h₂ := hasDerivAt_rotationExp_apply A 0 (y (ambient q))
  simp only [rotationExp_zero, one_apply_eq_self] at h₂
  have heq : y ∘ γ = fun s : ℝ => NormedSpace.exp (s • A) (y (ambient q)) := by
    funext s
    exact he (g s) q
  exact h₁.unique (heq.symm ▸ h₂)

/-- Sum of rotation coefficients in the tangent frame recovers the rotation velocity. -/
theorem frame_rotation_velocity (A : Amb n →L[ℝ] Amb n) (hA : SpinSkew A)
    (q : Config ι n) :
    ∑ I : Idx ι n 1, (A (q (I 0).1 : Amb n)) (I 0).2 • frame q (I 0) =
      fun x => A (q x : Amb n) := by
  classical
  let e := Equiv.funUnique (Fin 1) (ι × Fin n)
  rw [← e.symm.sum_comp]
  change (∑ a : ι × Fin n, (A (q a.1 : Amb n)) a.2 • frame q a) = _
  rw [Fintype.sum_prod_type]
  have hframe (x : ι) (v : Amb n) :
      (∑ i, v i • frame q (x, i)) = Pi.single x (tang (q x : Amb n) v) := by
    let P : Amb n →L[ℝ] Amb n :=
      ContinuousLinearMap.id ℝ _ - (innerSL ℝ (q x : Amb n)).smulRight (q x : Amb n)
    let S := ContinuousLinearMap.single ℝ (fun _ : ι => Amb n) x
    have h (i : Fin n) : frame q (x, i) = (S.comp P) (basisVec i) := rfl
    simp_rw [h, ← map_smul, ← map_sum, FormClasses.sum_smul_basisVec]
    rfl
  simp_rw [hframe]
  have ht (x : ι) : tang (q x : Amb n) (A (q x : Amb n)) = A (q x : Amb n) := by
    have h := hA (q x : Amb n) (q x : Amb n)
    have hh : ⟪(q x : Amb n), A (q x : Amb n)⟫_ℝ = 0 := by
      linarith [real_inner_comm (A (q x : Amb n)) (q x : Amb n)]
    simp [tang, hh]
  simp_rw [ht]
  funext x
  rw [Finset.sum_apply]
  change (∑ c, Pi.single c (A (q c : Amb n)) x) = _
  simp [Pi.single_apply]

/-- Pairing a rotation with the gradient of a scalar component of an equivariant map. -/
theorem rotation_gradient_pairing [Nonempty ι] (ν : Measure (Config ι n)) [IsFiniteMeasure ν]
    (y : (ι → Amb n) → Amb n) (hy : ContDiff ℝ (↑(⊤ : ℕ∞)) y)
    (he : ∀ (g : Amb n ≃ₗᵢ[ℝ] Amb n) (q : Config ι n),
      y (ambient (rotConfig g q)) = g (y (ambient q)))
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.transpose = -A) (v : Amb n) :
    ⟪oneCls ℝ ν (rotField A), cls ν (gradArray (fun u => ⟪v, y u⟫_ℝ))⟫_ℝ =
      ∫ q, ⟪v, Matrix.toEuclideanLin A (y (ambient q))⟫_ℝ ∂ν := by
  let H := ObsJets.matrixEnd n A
  have hH : SpinSkew H := by
    apply ObsJets.matrixEnd_skew (⟨A, ?_⟩ : Skew n)
    change A ∈ skewAdjoint (Matrix (Fin n) (Fin n) ℝ)
    rw [skewAdjoint.mem_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, hA]
  have hF : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun u => ⟪v, y u⟫_ℝ)  := ContDiff.inner ℝ contDiff_const hy
  have hU := ((Bg.LinkCosts.proof ι n ν Fintype.card_pos).1 A hA).1
  rw [one_class_inner (Bg.FormLinks.one_isClass hU) (gradient_closed ν _ hF).1]
  apply integral_congr_ae
  filter_upwards [] with q
  simp only [oneArr, rotField, gradArray, ← ObsJets.matrixEnd_apply]
  change (∑ I : Idx ι n 1, (H (q (I 0).1 : Amb n)) (I 0).2 *
      fderiv ℝ (fun u => ⟪v, y u⟫_ℝ) (ambient q) (frame q (I 0))) = _
  let D := fderiv ℝ (fun u => ⟪v, y u⟫_ℝ) (ambient q)
  change (∑ I : Idx ι n 1, (H (q (I 0).1 : Amb n)) (I 0).2 * D (frame q (I 0))) = _
  simp_rw [← smul_eq_mul, ← map_smul, ← map_sum, frame_rotation_velocity H hH q]
  change fderiv ℝ (fun u => ⟪v, y u⟫_ℝ) (ambient q) (fun x => H (q x : Amb n)) = _
  have hd := ((innerSL ℝ v).hasFDerivAt.comp (ambient q)
    (hy.differentiable (by simp) _).hasFDerivAt).fderiv
  change fderiv ℝ (fun u => ⟪v, y u⟫_ℝ) (ambient q) = _ at hd
  rw [hd, ContinuousLinearMap.comp_apply, equivariant_derivative y hy he H hH,
    ObsJets.matrixEnd_apply]
  rfl

end

end SigmaModel.MobResidualProof
