module

public import SigmaModel.Proofs.Cost.FixedRotation.RotationAlgebra
public import Mathlib.Analysis.Matrix.Normed

/-! Matrix and coefficient norm identities for PinVerticalBounds, L4626–L4641. -/

@[expose] public section

open scoped Matrix Matrix.Norms.Frobenius
namespace SigmaModel.PinVerticalProof

open Bg FormCalc CostFixedRotation

noncomputable section

/-- The vector of lower triangular entries of a rotation matrix. -/
def planeVector {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : EuclideanSpace ℝ (RotPlane n) :=
  WithLp.toLp 2 fun τ => A τ.1.2 τ.1.1

/-- Lower triangular coordinates form a linear map. -/
def planeVectorLinear {n : ℕ} : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (RotPlane n) :=
  { toFun := planeVector
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

theorem planeVector_norm_sq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : Aᵀ = -A) :
    ‖planeVector A‖ ^ 2 = soNormSq A := by
  let B := matrixCoeffs (fun (_ : Unit) => A)
  have h := rotation_matrix_norm B ()
  rw [matrixCoeffs_reconstruct _ (fun _ => hA)] at h
  have he : planeVector A = liftAtSite B () := by
    apply PiLp.ext
    intro τ
    change A τ.1.2 τ.1.1 = B ((), τ)
    rw [← generator_coord B () τ]
    change A τ.1.2 τ.1.1 = (spinMatrix (liftGenerator B ())) τ.1.2 τ.1.1
    rw [matrixCoeffs_reconstruct _ (fun _ => hA)]
  rw [he]
  exact h.symm

theorem planeVector_generator {n : ℕ} {G : Type} (h : LiftLabel G n → ℝ) (y : G) :
    planeVector (spinMatrix (liftGenerator h y)) = liftAtSite h y := by
  apply PiLp.ext
  intro τ
  exact generator_coord h y τ

/-- Frobenius norm squared in terms of the rotation trace. -/
theorem frobenius_sq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ‖A‖ ^ 2 = 2 * soNormSq A := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp_rw [Real.rpow_two]
  simp only [soNormSq, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  simp only [Real.norm_eq_abs, sq_abs]
  ring_nf

/-- Frobenius norm of the matrix of an endomorphism is bounded by its operator norm. -/
theorem spinMatrix_frobenius_le {n : ℕ} (R : Amb n →L[ℝ] Amb n) :
    ‖spinMatrix R‖ ≤ Real.sqrt n * ‖R‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (by positivity), Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (by positivity)]
  simp_rw [Real.rpow_two]
  rw [Finset.sum_comm]
  calc
    _ = ∑ j : Fin n, ‖R (EuclideanSpace.single j 1)‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, spinMatrix]
    _ ≤ ∑ _ : Fin n, ‖R‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro j _
      apply pow_le_pow_left₀ (norm_nonneg _)
      simpa using R.le_opNorm (EuclideanSpace.single j 1)
    _ = _ := by simp

/-- The coordinate matrix of an isometry is orthogonal. -/
theorem spinMatrix_orthogonal {n : ℕ} (R : Amb n →L[ℝ] Amb n)
    (hR : ∀ v, ‖R v‖ = ‖v‖) :
    (spinMatrix R)ᵀ * spinMatrix R = 1 := by
  let r : Amb n →ₗᵢ[ℝ] Amb n := ⟨R.toLinearMap, hR⟩
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hv := r.inner_map_map (EuclideanSpace.basisFun (ι := Fin n) ℝ i)
    (EuclideanSpace.basisFun (ι := Fin n) ℝ j)
  rw [(EuclideanSpace.basisFun (ι := Fin n) ℝ).inner_eq_ite, PiLp.inner_apply] at hv
  simpa [r, Bg.spinMatrix, EuclideanSpace.basisFun_apply, RCLike.inner_apply, mul_comm] using hv

theorem conj_sq {n : ℕ} (O A : Matrix (Fin n) (Fin n) ℝ) (hO : Oᵀ * O = 1) :
    soNormSq (O * A * Oᵀ) = soNormSq A := by
  unfold soNormSq
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
  have he : (O * Aᵀ * Oᵀ) * (O * A * Oᵀ) = O * (Aᵀ * A) * Oᵀ := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Oᵀ O (A * Oᵀ), hO, Matrix.one_mul]
  rw [← Matrix.mul_assoc O Aᵀ Oᵀ, he, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hO,
    Matrix.one_mul]

theorem conj_skew {n : ℕ} (O A : Matrix (Fin n) (Fin n) ℝ) (hA : Aᵀ = -A) :
    (O * A * Oᵀ)ᵀ = -(O * A * Oᵀ) := by
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hA, Matrix.mul_neg,
    Matrix.neg_mul, Matrix.mul_assoc]

theorem spinMatrix_sub_id {n : ℕ} (R : Amb n →L[ℝ] Amb n) :
    spinMatrix (R - ContinuousLinearMap.id ℝ (Amb n)) = spinMatrix R - 1 := by
  ext i j
  simp [spinMatrix, Matrix.one_apply]

theorem spinMatrix_norm_isometry {n : ℕ} (R : Amb n →L[ℝ] Amb n)
    (hR : ∀ v, ‖R v‖ = ‖v‖) : ‖spinMatrix R‖ ≤ Real.sqrt n := by
  apply (spinMatrix_frobenius_le R).trans
  apply mul_le_of_le_one_right (Real.sqrt_nonneg _)
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun v => by rw [hR, one_mul])

/-- Conjugation in the Euclidean plane coordinates preserves the norm. -/
theorem conjugate_plane_norm {n : ℕ} (R : Amb n →L[ℝ] Amb n)
    (hR : ∀ v, ‖R v‖ = ‖v‖) (A : Matrix (Fin n) (Fin n) ℝ) (hA : Aᵀ = -A) :
    ‖planeVector (spinMatrix R * A * (spinMatrix R)ᵀ)‖ = ‖planeVector A‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [planeVector_norm_sq _ (conj_skew _ _ hA), planeVector_norm_sq _ hA,
    conj_sq _ _ (spinMatrix_orthogonal R hR)]

/-- The change of a matrix under conjugation is linear in the norm of the
change of its rotation, uniformly at fixed dimension. -/
theorem conjugate_plane_sub_le {n : ℕ} (R : Amb n →L[ℝ] Amb n)
    (hR : ∀ v, ‖R v‖ = ‖v‖) (A : Matrix (Fin n) (Fin n) ℝ) (hA : Aᵀ = -A) :
    ‖planeVector (spinMatrix R * A * (spinMatrix R)ᵀ) - planeVector A‖ ≤
      (n + Real.sqrt n) * ‖R - ContinuousLinearMap.id ℝ (Amb n)‖ * ‖planeVector A‖ := by
  let O := spinMatrix R
  let E := O * A * Oᵀ - A
  have hE : Eᵀ = -E := by
    simp only [E, Matrix.transpose_sub, conj_skew _ _ hA, hA, neg_sub]
    abel
  have he : E = (O - 1) * A * Oᵀ + A * (O - 1)ᵀ := by
    simp only [E, Matrix.transpose_sub, Matrix.transpose_one, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
    abel
  have hnorm : ‖E‖ ≤ (n + Real.sqrt n) * ‖R - ContinuousLinearMap.id ℝ (Amb n)‖ * ‖A‖ := by
    have hO : ‖O‖ ≤ Real.sqrt n := spinMatrix_norm_isometry R hR
    have hD : ‖O - 1‖ ≤ Real.sqrt n * ‖R - ContinuousLinearMap.id ℝ (Amb n)‖ := by
      rw [← spinMatrix_sub_id]
      exact spinMatrix_frobenius_le _
    calc
      _ ≤ ‖(O - 1) * A * Oᵀ‖ + ‖A * (O - 1)ᵀ‖ := by rw [he]; exact norm_add_le _ _
      _ ≤ ‖O - 1‖ * ‖A‖ * ‖O‖ + ‖A‖ * ‖O - 1‖ := by
        apply add_le_add
        · refine (Matrix.frobenius_norm_mul _ _).trans ?_
          rw [Matrix.frobenius_norm_transpose]
          exact mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _)
        · exact (Matrix.frobenius_norm_mul _ _).trans_eq (by rw [Matrix.frobenius_norm_transpose])
      _ ≤ (Real.sqrt n * ‖R - ContinuousLinearMap.id ℝ (Amb n)‖) *
          ‖A‖ * Real.sqrt n + ‖A‖ *
            (Real.sqrt n * ‖R - ContinuousLinearMap.id ℝ (Amb n)‖) := by gcongr
      _ = _ := by
        rw [show Real.sqrt n * ‖R - ContinuousLinearMap.id ℝ (Amb n)‖ * ‖A‖ *
          Real.sqrt n = (Real.sqrt n)^2 * ‖R - ContinuousLinearMap.id ℝ (Amb n)‖ * ‖A‖ by ring,
          Real.sq_sqrt (by positivity : (0 : ℝ) ≤ n)]
        ring
  have hleft : planeVector E =
      planeVector (O * A * Oᵀ) - planeVector A := rfl
  rw [← hleft]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  have hn := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  rw [mul_pow, mul_pow, frobenius_sq E, frobenius_sq A,
    ← planeVector_norm_sq E hE, ← planeVector_norm_sq A hA] at hn
  rw [mul_pow, mul_pow]
  nlinarith only [hn]

/-- The matrix of a plane coefficient vector. -/
def planeMatrix {n : ℕ} : EuclideanSpace ℝ (RotPlane n) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  { toFun := fun h => spinMatrix (liftGenerator (fun a : LiftLabel Unit n => h a.2) ())
    map_add' := by
      intro h k
      ext i j
      simp only [spinMatrix, liftGenerator, sum_apply,
        smul_apply, PiLp.add_apply, add_smul, Finset.sum_add_distrib,
        PiLp.add_apply, Matrix.add_apply]
    map_smul' := by
      intro c h
      ext i j
      simp only [spinMatrix, liftGenerator, sum_apply,
        smul_apply, PiLp.smul_apply, smul_eq_mul, Matrix.smul_apply,
        RingHom.id_apply, ← smul_smul, ← Finset.smul_sum] }

theorem planeMatrix_site {n : ℕ} {G : Type} (h : LiftLabel G n → ℝ) (x : G) :
    planeMatrix (liftAtSite h x) = spinMatrix (liftGenerator h x) := by
  simp [planeMatrix, liftAtSite, liftGenerator]

theorem planeMatrix_skew {n : ℕ} (h : EuclideanSpace ℝ (RotPlane n)) :
    (planeMatrix h)ᵀ = -planeMatrix h := rotation_matrix_skew (fun a : LiftLabel Unit n => h a.2) ()

theorem planeVector_matrix {n : ℕ} (h : EuclideanSpace ℝ (RotPlane n)) :
    planeVector (planeMatrix h) = h := by
  exact planeVector_generator (fun a : LiftLabel Unit n => h a.2) ()

theorem planeMatrix_vector {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : Aᵀ = -A) :
    planeMatrix (planeVector A) = A := by
  let B := matrixCoeffs (fun (_ : Unit) => A)
  have h := matrixCoeffs_reconstruct _ (fun _ => hA) ()
  have he : planeVector A = liftAtSite B () := by
    rw [← h, planeVector_generator]
  rw [he, planeMatrix_site, h]

/-- Orthogonal projection on the vertical plane coefficients at one spin. -/
def projectPlane {n : ℕ} (q : Sph n) : EuclideanSpace ℝ (RotPlane n) →ₗ[ℝ]
    EuclideanSpace ℝ (RotPlane n) := {
  toFun := fun h => planeVector (verticalPart q (planeMatrix h))
  map_add' := by
    intro h k
    change planeVectorLinear (verticalPart q (planeMatrix (h + k))) =
      planeVectorLinear (verticalPart q (planeMatrix h)) +
        planeVectorLinear (verticalPart q (planeMatrix k))
    rw [map_add planeMatrix, ← map_add planeVectorLinear]
    congr 1
    simp only [verticalPart, horizontalPart, Matrix.add_mulVec,
      Matrix.vecMulVec_add, Matrix.add_vecMulVec]
    abel
  map_smul' := by
    intro c h
    change planeVectorLinear (verticalPart q (planeMatrix (c • h))) =
      c • planeVectorLinear (verticalPart q (planeMatrix h))
    rw [map_smul planeMatrix, ← map_smul planeVectorLinear]
    congr 1
    simp only [verticalPart, CostPathLength.horizontal_smul, smul_sub] }

theorem projectPlane_site {n : ℕ} {G : Type} (q : Config G n)
    (h : LiftLabel G n → ℝ) (x : G) :
    liftAtSite (pinVertical q h) x = projectPlane (q x) (liftAtSite h x) := by
  change planeVector (verticalPart (q x) (spinMatrix (liftGenerator h x))) =
    planeVector (verticalPart (q x) (planeMatrix (liftAtSite h x)))
  rw [planeMatrix_site]

theorem projectPlane_contract {n : ℕ} (q : Sph n) (h : EuclideanSpace ℝ (RotPlane n)) :
    ‖projectPlane q h‖ ≤ ‖h‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change ‖planeVector (verticalPart q (planeMatrix h))‖ ^ 2 ≤ ‖h‖ ^ 2
  have hs := planeVector_norm_sq (planeMatrix h) (planeMatrix_skew h)
  rw [planeVector_matrix] at hs
  rw [planeVector_norm_sq _ (PinProjections.proof n q _ (planeMatrix_skew h)).2.1, hs]
  exact (CostPathLength.projection_contract q _ (planeMatrix_skew h)).2

theorem projectPlane_horizontal {n : ℕ} (q : Sph n) (u : Amb n)
    (hu : inner ℝ (q : Amb n) u = 0) :
    projectPlane q (planeVector (spinMatrix (spinGenerator q u))) = 0 := by
  let A := spinMatrix (spinGenerator q u)
  have hA : Aᵀ = -A := ScreenGridRotation.spinMatrix_skew (LiftUncut.spinGenerator_skew _ _)
  have he : A = Matrix.vecMulVec u (q : Amb n) - Matrix.vecMulVec (q : Amb n) u := by
    ext i j
    simp [A, spinMatrix, spinGenerator, Matrix.vecMulVec_apply, EuclideanSpace.inner_single_right]
    ring
  have hq : (q : Amb n) ⬝ᵥ (q : Amb n) = 1 := by
    have hh := Shortest.inner_self_spin q
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at hh
    exact hh
  have hqu : u ⬝ᵥ (q : Amb n) = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at hu
    exact hu
  have hm : A *ᵥ (q : Amb n) = u := by
    rw [he, Matrix.sub_mulVec, Matrix.vecMulVec_mulVec, Matrix.vecMulVec_mulVec, hq, hqu]
    simp
  change planeVector (verticalPart q (planeMatrix (planeVector A))) = 0
  rw [planeMatrix_vector A hA]
  have hzero : verticalPart q A = 0 := by
    rw [verticalPart, horizontalPart, hm, ← he, sub_self]
  rw [hzero]
  exact map_zero planeVectorLinear

theorem projected_conjugate_error {n : ℕ}
    {C : ℝ} (hC : 0 < C)
    (hbound : ∀ (q V : Sph n), -1 < inner ℝ (V : Amb n) (q : Amb n) →
      ∀ h : Matrix (Fin n) (Fin n) ℝ, hᵀ = -h →
      soNormSq (verticalPart q (verticalPart V h) -
        verticalPart q (spinMatrix (shortestRotation V q) * h *
          (spinMatrix (shortestRotation V q))ᵀ)) ≤ C * dist q V ^ 4 * soNormSq h)
    (q V : Sph n) (hshort : -1 < inner ℝ (V : Amb n) (q : Amb n))
    (h : EuclideanSpace ℝ (RotPlane n)) :
    ‖projectPlane q (projectPlane V h) -
      projectPlane q (planeVector (spinMatrix (shortestRotation V q) * planeMatrix h *
        (spinMatrix (shortestRotation V q))ᵀ))‖ ≤ Real.sqrt C * dist q V ^ 2 * ‖h‖ := by
  let A := planeMatrix h
  let O := spinMatrix (shortestRotation (V : Amb n) (q : Amb n))
  have hA := planeMatrix_skew h
  have hV := (PinProjections.proof n V A hA).2.1
  have h₁ := (PinProjections.proof n q (verticalPart V A) hV).2.1
  have h₂ := (PinProjections.proof n q (O * A * Oᵀ) (conj_skew O A hA)).2.1
  let E := verticalPart q (verticalPart V A) - verticalPart q (O * A * Oᵀ)
  have hE : Eᵀ = -E := by simp only [E, Matrix.transpose_sub, h₁, h₂]; abel
  have he : projectPlane q (projectPlane V h) -
      projectPlane q (planeVector (O * A * Oᵀ)) = planeVector E := by
    change planeVector (verticalPart q (planeMatrix (planeVector (verticalPart V A)))) -
      planeVector (verticalPart q (planeMatrix (planeVector (O * A * Oᵀ)))) = _
    rw [planeMatrix_vector _ hV, planeMatrix_vector _ (conj_skew O A hA)]
    exact (map_sub planeVectorLinear _ _).symm
  rw [he]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [planeVector_norm_sq E hE, mul_pow, mul_pow, Real.sq_sqrt hC.le, ← pow_mul]
  have hh := hbound q V hshort A hA
  have hn := planeVector_norm_sq A hA
  change ‖planeVector (planeMatrix h)‖ ^ 2 = _ at hn
  rw [planeVector_matrix] at hn
  simpa only [E, O, ← hn] using hh

end
end SigmaModel.PinVerticalProof
