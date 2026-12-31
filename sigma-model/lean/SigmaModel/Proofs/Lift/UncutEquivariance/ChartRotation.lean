module

public import SigmaModel.Proofs.Lift.UncutEquivariance.ChartMatrix
public import SigmaModel.Proofs.Lift.UncutEquivariance.ChartRead
public import SigmaModel.Proofs.Lift.UncutEquivariance.ChartOpenRead

/-! Rotation of the parent chart and polynomial covariance for L4014. -/

public section

open scoped Matrix RealInnerProductSpace
open Matrix
namespace SigmaModel.LiftUncut

open SpinOutput

variable {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ}
variable (D : LiftChart X Y n) (r : Amb n ≃ₗᵢ[ℝ] Amb n)
variable (V : Config Y n) (z : LiftChart.Coord X n → ℝ)

theorem quadratic_rotate {I : Type} [Fintype I] [DecidableEq I]
    (R H : Matrix I I ℝ) (hR : Rᵀ * R = 1) (w z : I → ℝ) :
    spinChartQuadratic (R * H * Rᵀ) (R *ᵥ w) (R *ᵥ z) =
      spinChartQuadratic H w z := by
  have hdot (a b : I → ℝ) : (R *ᵥ a) ⬝ᵥ (R *ᵥ b) = a ⬝ᵥ b := by
    rw [dotProduct_comm, ← dotProduct_transpose_mulVec R a _,
      Matrix.mulVec_mulVec, hR, Matrix.one_mulVec, dotProduct_comm]
  have hvec : (R * H * Rᵀ) *ᵥ (R *ᵥ z) = R *ᵥ (H *ᵥ z) := by
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc, hR,
      Matrix.mul_one]
  have hq (K : Matrix I I ℝ) (a b : I → ℝ) :
      spinChartQuadratic K a b = (b ⬝ᵥ (K *ᵥ b)) / 2 - b ⬝ᵥ a := by
    unfold spinChartQuadratic Matrix.mulVec dotProduct
    simp_rw [Finset.mul_sum, mul_assoc]
  rw [hq, hq, hvec, hdot, hdot]

theorem perturbation_rotate [DecidableEq X] [DecidableEq Y]
    (hg : 0 ≤ spinNoise D.strength) (hs : 0 < Real.log D.strength ^ 3)
    (hsmall : spinNoise D.strength * (2 * (Real.log D.strength ^ 3) ^ 20) < 1)
    (hinv : ∀ q V, D.action (rotConfig r q) + D.cost (rotConfig r q) (rotConfig r V) =
      D.action q + D.cost q V) :
    D.perturbation (rotConfig r V) (gaussianRotation r *ᵥ z) = D.perturbation V z := by
  let R : Matrix (X × Fin n) (X × Fin n) ℝ := gaussianRotation r
  have hy : (fun i : X × Fin n => D.clip (rotConfig r V) (R *ᵥ z) i.1 i.2) =
      R *ᵥ (fun i : X × Fin n => D.clip V z i.1 i.2) := by
    funext ⟨x, i⟩
    rw [clip_rotate, gaussianRotation_apply]
  unfold LiftChart.perturbation
  dsimp only
  rw [read_rotate D r V z hg hs hsmall, hinv, hy, precision_rotate, drift_rotate,
    ← Matrix.mulVec_neg, quadratic_rotate R _ (rotation_orthogonal (X := X) r).1]
  simp only [clip_rotate, r.norm_map]

omit [Fintype Y] in
theorem openRead_fderiv_rotate [DecidableEq X] (w : LiftChart.Coord X n → ℝ) (x : X) :
    fderiv ℝ (fun y => D.openRead (rotConfig r V) y x) (gaussianRotation r *ᵥ z)
        (gaussianRotation r *ᵥ w) =
      r (fderiv ℝ (fun y => D.openRead V y x) z w) := by
  let R : Matrix (X × Fin n) (X × Fin n) ℝ := gaussianRotation r
  have hR₁ : Rᵀ * R = 1 := (rotation_orthogonal (X := X) r).1
  have hR₂ : R * Rᵀ = 1 := (rotation_orthogonal (X := X) r).2
  let E := X × Fin n → ℝ
  let A : E ≃ₗ[ℝ] E :=
    { Matrix.mulVecLin R with
      invFun := fun u => Rᵀ *ᵥ u
      left_inv := fun u => by
        change Rᵀ *ᵥ (R *ᵥ u) = u
        rw [Matrix.mulVec_mulVec, hR₁, Matrix.one_mulVec]
      right_inv := fun u => by
        change R *ᵥ (Rᵀ *ᵥ u) = u
        rw [Matrix.mulVec_mulVec, hR₂, Matrix.one_mulVec] }
  let C := A.toContinuousLinearEquiv
  have hfun : (fun y => D.openRead (rotConfig r V) y x) ∘ C =
      r.toContinuousLinearEquiv ∘ (fun y => D.openRead V y x) := by
    funext y
    exact openRead_rotate D r V y x
  have h := congrArg (fun f : E → Amb n => fderiv ℝ f z w) hfun
  rw [ContinuousLinearEquiv.comp_right_fderiv, ContinuousLinearEquiv.comp_fderiv] at h
  exact h

end SigmaModel.LiftUncut

