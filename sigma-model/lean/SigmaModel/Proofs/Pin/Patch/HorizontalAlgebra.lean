module

public import SigmaModel.Statements.Pin.Local
public import SigmaModel.Proofs.Lift.UncutEquivariance.Plane
public import SigmaModel.Proofs.Lift.Equivariance.HorizontalAlgebra
public import SigmaModel.Proofs.Bg.Sphere.Calculus.HorizontalGenerator

/-! PinPatchTensor, L4485–L4487: a horizontal generator stays horizontal under
finite linear combinations, as read in the lift plane coordinates. -/

public section

namespace SigmaModel.PinPatch

open scoped Matrix RealInnerProductSpace
open Bg

noncomputable section

variable {n : ℕ}

theorem vertical_generator (e : Sph n) (u : Amb n) :
    FormCalc.verticalPart (e : Amb n) (spinMatrix (spinGenerator e u)) = 0 := by
  obtain ⟨ht, he⟩ := LiftOneProof.generator_proj e u
  rw [← he]
  let w := spinProj (e : Amb n) u
  let G := spinGenerator (e : Amb n) w
  have hG : G e = w := (HorizontalGenerator.proof n e w ht).2.1
  have hm : spinMatrix G *ᵥ (e : Amb n) = fun j => w j := by
    funext j
    have h := DFunLike.congr_fun (Shortest.spinMatrix_toContinuousLinearMap G) (e : Amb n)
    rw [hG] at h
    exact congrArg (fun v : Amb n => v j) h
  unfold FormCalc.verticalPart FormCalc.horizontalPart
  rw [show spinMatrix (spinGenerator e (spinProj e u)) = spinMatrix G from rfl, hm]
  ext a b
  simp [G, spinMatrix, LocFreeMoment.spinGenerator_apply, Matrix.vecMulVec, w,
    EuclideanSpace.inner_single_right]
  ring

theorem vertical_of_column {X : Type*} (q : Config X n) (A : LiftLabel X n → ℝ)
    (x : X) (w : Amb n)
    (h : ∀ τ, A (x, τ) = liftPlaneCoord τ (spinGenerator (q x) w)) (τ : RotPlane n) :
    pinVertical q A (x, τ) = 0 := by
  have hg : liftGenerator A x = spinGenerator (q x) w := by
    unfold liftGenerator
    simp_rw [h]
    exact LiftUncut.generator_of_coords _ (LiftUncut.spinGenerator_skew _ _)
  unfold pinVertical
  rw [hg, vertical_generator]
  rfl

end

end SigmaModel.PinPatch
