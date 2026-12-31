module

public import SigmaModel.Proofs.Cost.FixedRotation.RotationAlgebra

/-! Sitewise projection calculus in the lift coordinates, L4617–L4624. -/

public section

open scoped Matrix

namespace SigmaModel.PinTransportCalc

open Bg FormCalc CostFixedRotation

variable {G : Type} {n : ℕ}

/-- The lift generator acts linearly on the coefficients at one site. -/
theorem generator_sub_scaled (A B : LiftLabel G n → ℝ) (c : G → ℝ) (x : G) :
    liftGenerator (fun a => A a - c a.1 * B a) x =
      liftGenerator A x - c x • liftGenerator B x := by
  simp only [liftGenerator, Finset.smul_sum]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro τ _
  calc
    _ = A (x, τ) • planeGenerator τ - (c x * B (x, τ)) • planeGenerator τ :=
      sub_smul (A (x, τ)) (c x * B (x, τ)) (planeGenerator τ)
    _ = _ := by rw [mul_smul]

/-- The corresponding identity in matrix coordinates. -/
theorem matrix_sub_scaled (A B : LiftLabel G n → ℝ) (c : G → ℝ) (x : G) :
    spinMatrix (liftGenerator (fun a => A a - c a.1 * B a) x) =
      spinMatrix (liftGenerator A x) - c x • spinMatrix (liftGenerator B x) := by
  rw [generator_sub_scaled]
  rfl

/-- Projection onto the vertical rotations is linear in the coefficients at each site. -/
theorem vertical_sub_scaled (q : Config G n) (A B : LiftLabel G n → ℝ)
    (c : G → ℝ) (x : G) (τ : RotPlane n) :
    pinVertical q (fun a => A a - c a.1 * B a) (x, τ) =
      pinVertical q A (x, τ) - c x * pinVertical q B (x, τ) := by
  have proj (a : LiftLabel G n → ℝ) :=
    (PinProjections.proof n (q x) _ (rotation_matrix_skew a x)).2.2.2.2.1
  simp only [pinVertical, proj]
  rw [matrix_sub_scaled]
  set P : Matrix (Fin n) (Fin n) ℝ := 1 - Matrix.vecMulVec (q x : Amb n) (q x : Amb n)
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]

/-- The vertical projection is idempotent. -/
theorem vertical_idem (q : Config G n) (A : LiftLabel G n → ℝ) :
    pinVertical q (pinVertical q A) = pinVertical q A := by
  let V := fun x => verticalPart (q x) (spinMatrix (liftGenerator A x))
  have proj (x : G) := PinProjections.proof n (q x) _ (rotation_matrix_skew A x)
  have h : pinVertical q A = matrixCoeffs V := by
    funext a
    rw [← generator_coord (matrixCoeffs V) a.1 a.2]
    change V a.1 a.2.1.2 a.2.1.1 =
      spinMatrix (liftGenerator (matrixCoeffs V) a.1) a.2.1.2 a.2.1.1
    rw [matrixCoeffs_reconstruct V (fun y => (proj y).2.1)]
  funext a
  rcases a with ⟨x, τ⟩
  change verticalPart (q x) (spinMatrix (liftGenerator (pinVertical q A) x))
    τ.1.2 τ.1.1 = _
  rw [h, matrixCoeffs_reconstruct V (fun y => (proj y).2.1)]
  rw [← generator_coord (matrixCoeffs V) x τ]
  change _ = spinMatrix (liftGenerator (matrixCoeffs V) x) τ.1.2 τ.1.1
  rw [matrixCoeffs_reconstruct V (fun y => (proj y).2.1)]
  change (V x - horizontalPart (q x) (V x)) τ.1.2 τ.1.1 = V x τ.1.2 τ.1.1
  rw [show horizontalPart (q x) (V x) = 0 from (proj x).2.2.2.2.2.2.2.2, sub_zero]

/-- Vertical projection commutes with subtraction. -/
theorem vertical_sub (q : Config G n) (A B : LiftLabel G n → ℝ) (x : G)
    (τ : RotPlane n) :
    pinVertical q (A - B) (x, τ) = pinVertical q A (x, τ) -
      pinVertical q B (x, τ) := by
  change pinVertical q (fun a => A a - B a) (x, τ) = _
  simpa only [one_mul] using vertical_sub_scaled q A B (fun _ => 1) x τ

/-- Subtracting a vertical correction preserves the physical velocity. -/
theorem action_sub_vertical (q : Config G n) (A B : LiftLabel G n → ℝ)
    (x : G) :
    liftGenerator (A - pinVertical q B) x (q x) = liftGenerator A x (q x) := by
  have h := generator_sub_scaled A (pinVertical q B) (fun _ => 1) x
  simp only [one_mul, one_smul] at h
  change liftGenerator (A - pinVertical q B) x = _ at h
  rw [h, sub_apply, (vertical_properties q B x).1, sub_zero]

/-- Reconstruct one lift coefficient from its vertical part and physical tangent velocity. -/
theorem coeff_eq_vertical_add_velocity {G : Type} {n : ℕ}
    (q : Config G n) (A : LiftLabel G n → ℝ) (x : G) (τ : RotPlane n) :
    A (x, τ) = pinVertical q A (x, τ) +
      (liftGenerator A x (q x)) τ.1.2 * (q x : Amb n) τ.1.1 -
      (q x : Amb n) τ.1.2 * (liftGenerator A x (q x)) τ.1.1 := by
  let M := spinMatrix (liftGenerator A x)
  have hk (j : Fin n) : (M *ᵥ (q x : Amb n)) j = (liftGenerator A x (q x)) j := by
    exact congrArg (fun v : Amb n => v j) (rotation_matrix_action A x (q x))
  rw [← generator_coord A x τ]
  change M τ.1.2 τ.1.1 = (M - horizontalPart (q x) M) τ.1.2 τ.1.1 + _ - _
  simp only [horizontalPart, Matrix.sub_apply, Matrix.vecMulVec_apply, hk]
  ring

/-- The site rotation norm is bounded by the vertical and physical tangent norms. -/
theorem norm_le_vertical_add_velocity {G : Type} {n : ℕ}
    (q : Config G n) (A : LiftLabel G n → ℝ) (x : G) :
    ‖liftAtSite A x‖ ≤ ‖liftAtSite (pinVertical q A) x‖ + ‖liftGenerator A x (q x)‖ := by
  have he : liftAtSite (horizontalCoeffs q A + pinVertical q A) x =
      liftAtSite (horizontalCoeffs q A) x + liftAtSite (pinVertical q A) x := by
    ext τ
    rfl
  rw [split_coeffs] at he
  rw [he]
  calc
    _ ≤ ‖liftAtSite (horizontalCoeffs q A) x‖ + ‖liftAtSite (pinVertical q A) x‖ :=
      norm_add_le _ _
    _ = _ := by rw [horizontal_norm, add_comm]


end SigmaModel.PinTransportCalc
