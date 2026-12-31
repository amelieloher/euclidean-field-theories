module

public import SigmaModel.Defs.Pin.History
public import SigmaModel.Proofs.Lift.UncutEquivariance.Plane
public import SigmaModel.Proofs.Screen.GridRotation.Planes
public import SigmaModel.Proofs.Cost.PathLength.LossCoefficients

/-! Rotation projection identities for CostFixedRotation, L4958–L4986. -/

public section

open scoped Matrix
namespace SigmaModel.CostFixedRotation

open Bg FormCalc

variable {G : Type} {n : ℕ}

theorem rotation_matrix_skew (A : LiftLabel G n → ℝ) (x : G) :
    (spinMatrix (liftGenerator A x)).transpose = -spinMatrix (liftGenerator A x) :=
  ScreenGridRotation.spinMatrix_skew (LiftUncut.generator_skew A x)

theorem rotation_matrix_action (A : LiftLabel G n → ℝ) (x : G) (v : Amb n) :
    Matrix.toEuclideanLin (spinMatrix (liftGenerator A x)) v = liftGenerator A x v :=
  DFunLike.congr_fun (Shortest.spinMatrix_toContinuousLinearMap _) v

private theorem plane_entry (a b : RotPlane n) :
    liftPlaneCoord a (planeGenerator b) = if a = b then 1 else 0 := by
  classical
  obtain ⟨⟨i,j⟩, hij⟩ := a
  obtain ⟨⟨k,l⟩, hkl⟩ := b
  simp only [liftPlaneCoord, spinMatrix, planeGenerator, spinGenerator, sub_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    EuclideanSpace.inner_single_right, PiLp.single_apply, PiLp.sub_apply, PiLp.smul_apply,
    smul_eq_mul, RCLike.conj_to_real, one_mul]
  change i < j at hij
  change k < l at hkl
  by_cases hik : i = k <;> by_cases hjl : j = l <;>
    by_cases hil : i = l <;> by_cases hjk : j = k <;>
    simp_all [eq_comm] <;> omega

theorem generator_coord (A : LiftLabel G n → ℝ) (x : G) (τ : RotPlane n) :
    liftPlaneCoord τ (liftGenerator A x) = A (x, τ) := by
  classical
  let c : (Amb n →L[ℝ] Amb n) →ₗ[ℝ] ℝ :=
    { toFun := liftPlaneCoord τ
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  change c (liftGenerator A x) = _
  simp [liftGenerator, map_sum, map_smul, show ∀ b, c (planeGenerator b) =
    if τ = b then 1 else 0 from plane_entry τ]

theorem rotation_matrix_norm (A : LiftLabel G n → ℝ) (x : G) :
    soNormSq (spinMatrix (liftGenerator A x)) = ‖liftAtSite A x‖ ^ 2 := by
  classical
  let M := spinMatrix (liftGenerator A x)
  have hs := (LabelBasis.proof Unit n).1 (fun _ => M)
    (fun _ => rotation_matrix_skew A x)
  have hn := hs.2
  rw [Fintype.sum_prod_type] at hn
  simp only [Fintype.sum_unique, labelCoeff, M] at hn
  rw [PiLp.norm_sq_eq_of_L2]
  rw [hn]
  apply Finset.sum_congr rfl
  intro τ _
  have h := generator_coord A x τ
  change spinMatrix (liftGenerator A x) τ.1.2 τ.1.1 = A (x, τ) at h
  have hsk := congrArg (fun B : Matrix (Fin n) (Fin n) ℝ => B τ.1.1 τ.1.2)
    (rotation_matrix_skew A x)
  change spinMatrix (liftGenerator A x) τ.1.2 τ.1.1 =
    -spinMatrix (liftGenerator A x) τ.1.1 τ.1.2 at hsk
  change _ = ‖A (x, τ)‖ ^ 2
  rw [Real.norm_eq_abs, sq_abs]
  rw [← h, hsk, neg_sq]

/-- Read a skew matrix in the lower-triangular lift coordinates. -/
def matrixCoeffs (A : G → Matrix (Fin n) (Fin n) ℝ) : LiftLabel G n → ℝ :=
  fun α => A α.1 α.2.1.2 α.2.1.1

theorem matrixCoeffs_reconstruct (A : G → Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ x, (A x).transpose = -A x) (x : G) :
    spinMatrix (liftGenerator (matrixCoeffs A) x) = A x := by
  ext i j
  have hsk := rotation_matrix_skew (matrixCoeffs A) x
  rcases lt_trichotomy j i with hj | rfl | hi
  · exact generator_coord (matrixCoeffs A) x ⟨(j,i), hj⟩
  · have h₁ := congrArg (fun B : Matrix (Fin n) (Fin n) ℝ => B j j) hsk
    have h₂ := congrArg (fun B : Matrix (Fin n) (Fin n) ℝ => B j j) (hA x)
    change spinMatrix (liftGenerator (matrixCoeffs A) x) j j =
      -spinMatrix (liftGenerator (matrixCoeffs A) x) j j at h₁
    change A x j j = -A x j j at h₂
    linarith
  · have h₁ := congrArg (fun B : Matrix (Fin n) (Fin n) ℝ => B i j) hsk
    have h₂ := congrArg (fun B : Matrix (Fin n) (Fin n) ℝ => B i j) (hA x)
    have h₃ := generator_coord (matrixCoeffs A) x ⟨(i,j),hi⟩
    change spinMatrix (liftGenerator (matrixCoeffs A) x) j i =
      -spinMatrix (liftGenerator (matrixCoeffs A) x) i j at h₁
    change A x j i = -A x i j at h₂
    change spinMatrix (liftGenerator (matrixCoeffs A) x) j i = A x j i at h₃
    linarith

theorem matrixCoeffs_norm (A : G → Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ x, (A x).transpose = -A x) (x : G) :
    ‖liftAtSite (matrixCoeffs A) x‖ = Real.sqrt (soNormSq (A x)) := by
  rw [← matrixCoeffs_reconstruct A hA x, rotation_matrix_norm, Real.sqrt_sq (norm_nonneg _)]

/-- The horizontal component in lift coordinates. -/
noncomputable def horizontalCoeffs (q : Config G n) (A : LiftLabel G n → ℝ) :=
  matrixCoeffs (fun x => horizontalPart (q x) (spinMatrix (liftGenerator A x)))

theorem split_coeffs (q : Config G n) (A : LiftLabel G n → ℝ) :
    horizontalCoeffs q A + pinVertical q A = A := by
  ext α
  change (horizontalPart (q α.1) (spinMatrix (liftGenerator A α.1))) α.2.1.2 α.2.1.1 +
    (verticalPart (q α.1) (spinMatrix (liftGenerator A α.1))) α.2.1.2 α.2.1.1 = A α
  rw [verticalPart, Matrix.sub_apply, add_sub_cancel]
  exact generator_coord A α.1 α.2

theorem horizontal_norm (q : Config G n) (A : LiftLabel G n → ℝ) (x : G) :
    ‖liftAtSite (horizontalCoeffs q A) x‖ = ‖liftGenerator A x (q x)‖ := by
  have h (x : G) := PinProjections.proof n (q x) _ (rotation_matrix_skew A x)
  rw [horizontalCoeffs, matrixCoeffs_norm _ (fun x => (h x).1),
    (h x).2.2.2.2.2.1, rotation_matrix_action, Real.sqrt_sq (norm_nonneg _)]

theorem vertical_properties (q : Config G n) (A : LiftLabel G n → ℝ) (x : G) :
    liftGenerator (pinVertical q A) x (q x) = 0 ∧
      ‖liftAtSite (pinVertical q A) x‖ ≤ ‖liftAtSite A x‖ := by
  have h (y : G) := PinProjections.proof n (q y) _ (rotation_matrix_skew A y)
  let V : G → Matrix (Fin n) (Fin n) ℝ :=
    fun y => verticalPart (q y) (spinMatrix (liftGenerator A y))
  have he : pinVertical q A = matrixCoeffs V := rfl
  constructor
  · rw [he, ← rotation_matrix_action, matrixCoeffs_reconstruct V (fun y => (h y).2.1)]
    exact (h x).2.2.2.1
  · rw [he, matrixCoeffs_norm V (fun y => (h y).2.1)]
    apply Real.sqrt_le_iff.mpr
    refine ⟨norm_nonneg _, ?_⟩
    rw [← rotation_matrix_norm]
    exact (le_add_of_nonneg_left (by rw [(h x).2.2.2.2.2.1]; positivity)).trans_eq
      (h x).2.2.2.2.2.2.1.symm

end SigmaModel.CostFixedRotation
