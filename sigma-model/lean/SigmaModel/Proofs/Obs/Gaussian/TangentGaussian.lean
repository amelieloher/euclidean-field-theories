module

public import SigmaModel.Proofs.Obs.Gaussian.Coordinates

/-! # `TangentGaussian` (L1107–L1115 and L1132–L1141)

Identify the radial and mixed matrix blocks, then apply the tangent
Schur complement and complete the square at the tangent mean.
-/

@[expose] public section

open Matrix
open scoped Matrix Kronecker

namespace SigmaModel.GaussianCoordinates

noncomputable section

variable {ι ρ : Type} [Fintype ι] [DecidableEq ι] [Fintype ρ] {n : ℕ}

def covariance (C : Matrix ι ι ℝ) (T : ι → Sph n) :
    Matrix (TangentIndex ι n) (TangentIndex ι n) ℝ :=
  tangentRows T * componentwise n C * (tangentRows T)ᵀ

def design (D : Matrix ρ ι ℝ) (T : ι → Sph n) : Matrix (AmbientIndex ρ n) (TangentIndex ι n) ℝ :=
  componentwise n D * (tangentRows T)ᵀ

def precisionKernel (D : Matrix ρ ι ℝ) (C : Matrix ι ι ℝ) (T : ι → Sph n) (x y : ι) :
    Amb n →L[ℝ] Amb n :=
  tangentError D C T x y +
    (Dᵀ * D) x y • (tangL (T x : Amb n) ∘L tangL (T y : Amb n))

private def cross (C : Matrix ι ι ℝ) (T : ι → Sph n) :
    Matrix (TangentIndex ι n) ι ℝ :=
  tangentRows T * componentwise n C⁻¹ * radialCols T

theorem radial_entries (C : Matrix ι ι ℝ) (T : ι → Sph n) (x y : ι) :
    (C⁻¹ + radialError C T) x y = C⁻¹ x y * inner ℝ (T x : Amb n) (T y : Amb n) := by
  rw [Matrix.add_apply, radialError, norm_sub_sq_real, norm_eq_of_mem_sphere,
    norm_eq_of_mem_sphere]
  ring

private theorem radial_matrix (C : Matrix ι ι ℝ) (T : ι → Sph n) :
    (radialCols T)ᵀ * componentwise n C⁻¹ * radialCols T = C⁻¹ + radialError C T := by
  apply Matrix.ext_of_mulVec_single
  intro y
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, radialCols_mulVec, Matrix.mulVec_single_one]
  funext x
  rw [radialCols_transpose_mulVec, componentwise_action, inner_sum, Matrix.col_apply,
    radial_entries]
  simp [Pi.single_apply, apply_ite, inner_smul_right]

private theorem injective_of_left_inverse {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    {L : Matrix β α ℝ} {R : Matrix α β ℝ} (h : L * R = 1) :
    Function.Injective R.mulVec := by
  intro v w hvw
  have hvw' := congrArg L.mulVec hvw
  simpa only [Matrix.mulVec_mulVec, h, Matrix.one_mulVec] using hvw'

theorem covariance_posDef {C : Matrix ι ι ℝ} (T : ι → Sph n) (hC : C.PosDef) :
    (covariance C T).PosDef := by
  have h := (componentwise_posDef (n := n) hC).conjTranspose_mul_mul_same
    (injective_of_left_inverse (orthogonalFrame T).row)
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose,
    covariance] using h

private theorem radial_posDef {C : Matrix ι ι ℝ} (T : ι → Sph n) (hC : C.PosDef) :
    (C⁻¹ + radialError C T).PosDef := by
  have h := (componentwise_posDef (n := n) hC.inv).conjTranspose_mul_mul_same
    (injective_of_left_inverse (orthogonalFrame T).col)
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial, radial_matrix C T] at h

theorem radial_det_pos {C : Matrix ι ι ℝ} (T : ι → Sph n) (hC : C.PosDef) :
    0 < (1 + C * radialError C T).det := by
  have he : 1 + C * radialError C T = C * (C⁻¹ + radialError C T) := by
    rw [Matrix.mul_add, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hC.isUnit)]
  rw [he, Matrix.det_mul]
  exact mul_pos hC.det_pos (radial_posDef T hC).det_pos

private theorem cross_action (C : Matrix ι ι ℝ) (T : ι → Sph n) (v : ι → ℝ) (x : ι) :
    (tangentFields T (cross C T *ᵥ v) x : Amb n) = ∑ y, v y • mixedError C T x y := by
  rw [cross, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, radialCols_mulVec,
    tangentRows_project]
  change tangL (T x : Amb n)
    (unflatten (componentwise n C⁻¹ *ᵥ flatten (fun y => v y • (T y : Amb n))) x) = _
  rw [componentwise_action]
  simp only [map_sum, map_smul, mixedError, ← tang_apply, smul_comm (C⁻¹ x _) (v _)]

private theorem cross_transpose_action {C : Matrix ι ι ℝ} (T : ι → Sph n) (hC : C.PosDef)
    (v : TangentIndex ι n → ℝ) (y : ι) :
    ((cross C T)ᵀ *ᵥ v) y =
      ∑ x, inner ℝ (mixedError C T x y) (tangentFields T v x : Amb n) := by
  have hsym : (C⁻¹)ᵀ = C⁻¹ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hC.inv.isHermitian.eq
  rw [cross, Matrix.transpose_mul, Matrix.transpose_mul, componentwise_transpose, hsym,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, tangentRows_transpose_mulVec,
    radialCols_transpose_mulVec, componentwise_action, inner_sum]
  apply Finset.sum_congr rfl
  intro x _
  have hxy : C⁻¹ y x = C⁻¹ x y := (congrArg (fun A : Matrix ι ι ℝ => A x y) hsym)
  rw [mixedError, inner_smul_right, real_inner_smul_left, hxy]
  congr 1
  exact (real_inner_comm _ _).trans ((inner_tang (T x) (tangentFields T v x) _).symm.trans
    (real_inner_comm _ _))

omit [Fintype ι] [DecidableEq ι] in
theorem field_add (T : ι → Sph n) (u v : TangentIndex ι n → ℝ) (x : ι) :
    (tangentFields T (u + v) x : Amb n) = tangentFields T u x + tangentFields T v x := by
  change (↑((tangentBasis (T x)).repr.symm (unflatten u x + unflatten v x)) : Amb n) = _
  simp only [map_add, Submodule.coe_add, tangentFields]

omit [Fintype ι] [DecidableEq ι] in
theorem field_sub (T : ι → Sph n) (u v : TangentIndex ι n → ℝ) (x : ι) :
    (tangentFields T (u - v) x : Amb n) = tangentFields T u x - tangentFields T v x := by
  change (↑((tangentBasis (T x)).repr.symm (unflatten u x - unflatten v x)) : Amb n) = _
  simp only [map_sub, Submodule.coe_sub, tangentFields]

omit [Fintype ι] [DecidableEq ι] in
private theorem field_neg (T : ι → Sph n) (u : TangentIndex ι n → ℝ) (x : ι) :
    (tangentFields T (-u) x : Amb n) = - (tangentFields T u x : Amb n) := by
  change (↑((tangentBasis (T x)).repr.symm (-unflatten u x)) : Amb n) = _
  simp only [map_neg, Submodule.coe_neg, tangentFields]

omit [Fintype ι] [DecidableEq ι] in
theorem field_smul (T : ι → Sph n) (g : ℝ) (u : TangentIndex ι n → ℝ) (x : ι) :
    (tangentFields T (g • u) x : Amb n) = g • (tangentFields T u x : Amb n) := by
  change (↑((tangentBasis (T x)).repr.symm (g • unflatten u x)) : Amb n) = _
  simp only [map_smul, Submodule.coe_smul, tangentFields]

private theorem covariance_inv_eq {C : Matrix ι ι ℝ} (T : ι → Sph n) (hC : C.PosDef) :
    (covariance C T)⁻¹ = tangentRows T * componentwise n C⁻¹ * (tangentRows T)ᵀ -
      cross C T * (C⁻¹ + radialError C T)⁻¹ * (cross C T)ᵀ := by
  have hsym : (C⁻¹)ᵀ = C⁻¹ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hC.inv.isHermitian.eq
  have h := Bg.GaussianTangentInverse.proof (tangentRows T) (radialCols T)
    (componentwise n C⁻¹) (orthogonalFrame T) (componentwise_posDef hC.inv)
  rw [componentwise_inv, Matrix.nonsing_inv_nonsing_inv C
    ((Matrix.isUnit_iff_isUnit_det _).mp hC.isUnit), radial_matrix C T] at h
  simpa only [covariance, cross, Matrix.transpose_mul, Matrix.transpose_transpose,
    componentwise_transpose, hsym, Matrix.mul_assoc] using h

theorem covariance_det {C : Matrix ι ι ℝ} (T : ι → Sph n) (hC : C.PosDef) :
    (covariance C T).det = C.det ^ (n - 1) * (1 + C * radialError C T).det := by
  have h := Bg.GaussianTangentDet.proof (tangentRows T) (radialCols T)
    (componentwise n C⁻¹) (orthogonalFrame T) (componentwise_posDef hC.inv)
  rw [componentwise_inv, Matrix.nonsing_inv_nonsing_inv C
    ((Matrix.isUnit_iff_isUnit_det _).mp hC.isUnit), radial_matrix C T] at h
  have he : (1 + C * radialError C T).det = C.det * (C⁻¹ + radialError C T).det := by
    rw [← Matrix.det_mul, Matrix.mul_add,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hC.isUnit)]
  rw [covariance, h, he, componentwise, Matrix.det_kronecker, Matrix.det_one, one_pow,
    mul_one, Matrix.det_nonsing_inv, Ring.inverse_eq_inv, inv_pow, inv_inv, Fintype.card_fin]
  cases n with
  | zero =>
    by_cases hi : Nonempty ι
    · obtain ⟨x⟩ := hi
      have h := Bg.HarmonicsZonal.tangent_finrank (T x)
      omega
    · let : IsEmpty ι := not_nonempty_iff.mp hi
      simp
  | succ n =>
    simp only [Nat.succ_sub_one, pow_succ]
    ring

theorem design_gram (D : Matrix ρ ι ℝ) (T : ι → Sph n) :
    (design D T)ᵀ * design D T = tangentRows T * componentwise n (Dᵀ * D) * (tangentRows T)ᵀ := by
  simp only [design, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
    ← componentwise_gram]

theorem design_gram_posDef (D : Matrix ρ ι ℝ) (T : ι → Sph n) (hD : (Dᵀ * D).PosDef) :
    ((design D T)ᵀ * design D T).PosDef := by
  rw [design_gram]
  have h := (componentwise_posDef (n := n) hD).conjTranspose_mul_mul_same
    (injective_of_left_inverse (orthogonalFrame T).row)
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using h

theorem affine_norm (D : Matrix ρ ι ℝ) (T : ι → Sph n) (F : ρ → Amb n)
    (u : TangentIndex ι n → ℝ) :
    let r := design D T *ᵥ u + flatten F
    ∑ x, ‖affineField D F (fun y => (tangentFields T u y : Amb n)) x‖ ^ 2 = r ⬝ᵥ r := by
  dsimp only
  let r := design D T *ᵥ u + flatten F
  have he : unflatten r = affineField D F (fun y => (tangentFields T u y : Amb n)) := by
    funext x
    change unflatten (design D T *ᵥ u) x + F x = _
    rw [design, ← Matrix.mulVec_mulVec, tangentRows_transpose_mulVec, componentwise_action]
    rfl
  change _ = r ⬝ᵥ r
  rw [← flatten_unflatten r, dotProduct_flatten, he]
  simp only [real_inner_self_eq_norm_sq]

def meanCoords (D : Matrix ρ ι ℝ) (C : Matrix ι ι ℝ) (T : ι → Sph n) (F : ρ → Amb n) :
    TangentIndex ι n → ℝ :=
  -(covariance C T *ᵥ ((design D T)ᵀ *ᵥ flatten F))

theorem mean_field (D : Matrix ρ ι ℝ) (C : Matrix ι ι ℝ) (T : ι → Sph n) (F : ρ → Amb n)
    (x : ι) : (tangentFields T (meanCoords D C T F) x : Amb n) = tangentMean D C T F x := by
  rw [meanCoords, field_neg, covariance, project_action, design, Matrix.transpose_mul,
    Matrix.transpose_transpose, componentwise_transpose, ← Matrix.mulVec_mulVec,
    tangentRows_project]
  simp only [componentwise_action, tangentMean, Matrix.transpose_apply]

private theorem cross_form_action {C : Matrix ι ι ℝ} (T : ι → Sph n) (hC : C.PosDef)
    (u : TangentIndex ι n → ℝ) (x : ι) :
    (tangentFields T ((cross C T * (C⁻¹ + radialError C T)⁻¹ * (cross C T)ᵀ) *ᵥ u) x :
      Amb n) =
      ∑ y, ∑ w, ∑ w', (C⁻¹ + radialError C T)⁻¹ w w' •
        (inner ℝ (mixedError C T y w') (tangentFields T u y : Amb n) • mixedError C T x w) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, cross_action]
  change (∑ w, (∑ w', (C⁻¹ + radialError C T)⁻¹ w w' *
    ((cross C T)ᵀ *ᵥ u) w') • mixedError C T x w) = _
  simp_rw [cross_transpose_action T hC, Finset.mul_sum, Finset.sum_smul, smul_smul]
  calc
    _ = ∑ w, ∑ y, ∑ w', ((C⁻¹ + radialError C T)⁻¹ w w' *
        inner ℝ (mixedError C T y w') (tangentFields T u y : Amb n)) • mixedError C T x w :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

theorem precision_action (D : Matrix ρ ι ℝ) {C : Matrix ι ι ℝ} (T : ι → Sph n)
    (hC : C.PosDef) (u : TangentIndex ι n → ℝ) (x : ι) :
    (tangentFields T ((covariance C T)⁻¹ *ᵥ u) x : Amb n) =
      ∑ y, precisionKernel D C T x y (tangentFields T u y : Amb n) := by
  rw [covariance_inv_eq T hC, Matrix.sub_mulVec, field_sub, project_action,
    cross_form_action T hC]
  rw [← tang_apply, map_sum]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro y _
  have hfix : tangL (T y : Amb n) (tangentFields T u y : Amb n) = tangentFields T u y :=
    (tang_apply _ _).trans (tang_eq_self _ _)
  simp only [precisionKernel, tangentError, _root_.add_apply, _root_.sub_apply, _root_.smul_apply,
    ContinuousLinearMap.comp_apply, _root_.sum_apply, ContinuousLinearMap.smulRight_apply,
    coe_innerSL_apply, hfix, Matrix.sub_apply, sub_smul, map_smul]
  abel

private theorem error_action (D : Matrix ρ ι ℝ) {C : Matrix ι ι ℝ} (T : ι → Sph n)
    (hC : C.PosDef) (u : TangentIndex ι n → ℝ) (x : ι) :
    (tangentFields T (((covariance C T)⁻¹ - (design D T)ᵀ * design D T) *ᵥ u) x : Amb n) =
      ∑ y, tangentError D C T x y (tangentFields T u y : Amb n) := by
  rw [Matrix.sub_mulVec, field_sub, precision_action D T hC, design_gram, project_action]
  rw [← tang_apply, map_sum]
  have hfix (y : ι) : tangL (T y : Amb n) (tangentFields T u y : Amb n) = tangentFields T u y :=
    (tang_apply _ _).trans (tang_eq_self _ _)
  simp only [precisionKernel, _root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
    hfix, map_smul, Finset.sum_add_distrib, add_sub_cancel_right]

theorem error_form (D : Matrix ρ ι ℝ) {C : Matrix ι ι ℝ} (T : ι → Sph n) (hC : C.PosDef)
    (u : TangentIndex ι n → ℝ) :
    fieldForm (tangentError D C T) (fun x => (tangentFields T u x : Amb n)) =
      u ⬝ᵥ (((covariance C T)⁻¹ - (design D T)ᵀ * design D T) *ᵥ u) := by
  rw [tangent_dotProduct T]
  simp only [error_action D T hC, inner_sum, fieldForm]

theorem precision_form (D : Matrix ρ ι ℝ) {C : Matrix ι ι ℝ} (T : ι → Sph n) (hC : C.PosDef)
    (u : TangentIndex ι n → ℝ) :
    fieldForm (precisionKernel D C T) (fun x => (tangentFields T u x : Amb n)) =
      u ⬝ᵥ ((covariance C T)⁻¹ *ᵥ u) := by
  rw [tangent_dotProduct T]
  simp only [precision_action D T hC, inner_sum, fieldForm]

theorem stationary_square (D : Matrix ρ ι ℝ) {C : Matrix ι ι ℝ} (T : ι → Sph n)
    (hC : C.PosDef) (F : ρ → Amb n) (u : TangentIndex ι n → ℝ) :
    let B := design D T
    let P := (covariance C T)⁻¹
    let μ := meanCoords D C T F
    let f := flatten F
    let E := P - Bᵀ * B
    let r := B *ᵥ μ + f
    (u - μ) ⬝ᵥ (P *ᵥ (u - μ)) - (B *ᵥ u + f) ⬝ᵥ (B *ᵥ u + f) =
      -(r ⬝ᵥ r) + u ⬝ᵥ (E *ᵥ u) - μ ⬝ᵥ (E *ᵥ μ) := by
  dsimp only
  apply Bg.GaussianStationarySquare.proof _ _ _ _ _ (covariance_posDef T hC).inv.isHermitian
  rw [meanCoords, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul,
    Matrix.one_mulVec]
  exact (Matrix.isUnit_iff_isUnit_det _).mp (covariance_posDef T hC).isUnit

end

end SigmaModel.GaussianCoordinates

namespace SigmaModel

open GaussianCoordinates

theorem TangentGaussian.proof : TangentGaussian.Stmt := by
  intro ι ρ _ _ _ n T D C hC
  refine ⟨radial_entries C T, radial_det_pos T hC, ?_, ?_⟩
  · intro z x
    let u := tangentCoords T z
    let v := covariance C T *ᵥ u
    have haction := precision_action D T hC v x
    have hc : (covariance C T)⁻¹ *ᵥ v = u := by
      dsimp only [v]
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul, Matrix.one_mulVec]
      exact (Matrix.isUnit_iff_isUnit_det _).mp (covariance_posDef T hC).isUnit
    rw [hc] at haction
    simp only [u, tangentFields_coords] at haction
    have hv (y : ι) : (tangentFields T v y : Amb n) =
        tang (T y : Amb n) (∑ w, C y w • (z w : Amb n)) := by
      dsimp only [v, covariance, u]
      rw [project_action, tangentFields_coords]
    simpa only [hv, precisionKernel] using haction.symm
  · intro F z
    dsimp only
    let u := tangentCoords T z
    have hu (x : ι) : tangentFields T u x = z x := by simp [u]
    have hm := mean_field D C T F
    refine ⟨fun x => ?_, ?_⟩
    · rw [← hm]
      exact spin_inner_tangent _ _
    · have h := stationary_square D T hC F u
      dsimp only at h
      rw [← precision_form D T hC, ← affine_norm, ← affine_norm, ← error_form D T hC,
        ← error_form D T hC] at h
      simp only [field_sub, hu, hm] at h
      unfold precisionKernel at h
      linarith

end SigmaModel
