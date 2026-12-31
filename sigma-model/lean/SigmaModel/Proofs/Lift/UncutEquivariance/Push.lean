module

public import SigmaModel.Proofs.Lift.UncutEquivariance.ChartRotation
public import SigmaModel.Proofs.Lift.UncutEquivariance.Plane

/-! Rotation of the differential pushforward in L4011–L4014. -/

public section

open scoped Matrix
namespace SigmaModel.LiftUncut

open Bg

variable {X Y : Type} [Fintype X] {n : ℕ}

@[expose] noncomputable def horizontalCoords (q : Config X n) (u : X → Amb n)
    (x : LiftLabel X n) : ℝ :=
  liftPlaneCoord x.2 (spinGenerator (q x.1) (u x.1))

omit [Fintype X] in
private theorem horizontalCoords_rotate (q : Config X n) (u : X → Amb n)
    (r : Amb n ≃ₗᵢ[ℝ] Amb n) :
    horizontalCoords (rotConfig r q) (fun x => r (u x)) =
      liftConj r (horizontalCoords q u) := by
  have hu (x : X) : liftGenerator (horizontalCoords q u) x = spinGenerator (q x) (u x) := by
    change ∑ τ : RotPlane n, liftPlaneCoord τ (spinGenerator (q x) (u x)) •
      planeGenerator τ = spinGenerator (q x) (u x)
    exact generator_of_coords (spinGenerator (q x : Amb n) (u x))
      (spinGenerator_skew (q x : Amb n) (u x))
  funext x
  change liftPlaneCoord x.2 (spinGenerator (r (q x.1)) (r (u x.1))) =
    liftPlaneCoord x.2 (r.toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((liftGenerator (horizontalCoords q u) x.1).comp
        r.symm.toContinuousLinearEquiv.toContinuousLinearMap))
  rw [hu]
  exact congrArg (liftPlaneCoord x.2) (spinGenerator_rotate r _ _)

variable (C : LiftChart X Y n)

@[expose] noncomputable def chartVelocity (q : Config X n) (V : Config Y n)
    (w : X × Fin n → ℝ) (x : X) : Amb n :=
  -(fderiv ℝ (fun y => C.openRead V y x) (C.coordinates q V) w)

private theorem chartVelocity_rotate [DecidableEq X] (q : Config X n) (V : Config Y n)
    (r : Amb n ≃ₗᵢ[ℝ] Amb n) (w : X × Fin n → ℝ) :
    chartVelocity C (rotConfig r q) (rotConfig r V) (SpinOutput.gaussianRotation r *ᵥ w) =
      fun x => r (chartVelocity C q V w x) := by
  funext x
  unfold chartVelocity
  rw [coords_rotate, openRead_fderiv_rotate, map_neg]

@[expose] noncomputable def chartPush (q : Config X n) (V : Config Y n)
    (w : X × Fin n → ℝ) : LiftLabel X n → ℝ :=
  horizontalCoords q (chartVelocity C q V w)

theorem chartPush_rotate [DecidableEq X] (q : Config X n) (V : Config Y n)
    (r : Amb n ≃ₗᵢ[ℝ] Amb n) (w : X × Fin n → ℝ) :
    chartPush C (rotConfig r q) (rotConfig r V) (SpinOutput.gaussianRotation r *ᵥ w) =
      liftConj r (chartPush C q V w) := by
  unfold chartPush
  rw [chartVelocity_rotate, horizontalCoords_rotate]

omit [Fintype X] in
theorem chartPush_zero (q : Config X n) (V : Config Y n) : chartPush C q V 0 = 0 := by
  funext x
  unfold chartPush horizontalCoords chartVelocity
  rw [map_zero, neg_zero]
  simp [liftPlaneCoord, spinMatrix, spinGenerator]

end SigmaModel.LiftUncut
