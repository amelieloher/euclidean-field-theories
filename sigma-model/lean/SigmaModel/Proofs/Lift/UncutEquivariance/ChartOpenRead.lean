module

public import SigmaModel.Proofs.Lift.UncutEquivariance.ChartProjection

/-! Rotation of the parent chart and polynomial covariance for L4014. -/

public section

open scoped Matrix RealInnerProductSpace
open Matrix
namespace SigmaModel.LiftUncut

open SpinOutput

variable {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ}
variable (D : LiftChart X Y n) (r : Amb n ≃ₗᵢ[ℝ] Amb n)
variable (V : Config Y n) (z : LiftChart.Coord X n → ℝ)

omit [Fintype Y] in
theorem openRead_rotate [DecidableEq X] (x : X) :
    D.openRead (rotConfig r V) (gaussianRotation r *ᵥ z) x =
      r (D.openRead V z x) :=
  graph_rotate r (V (D.parent x)) _ _ (project_rotate r z (V (D.parent x)) x) _

omit [Fintype Y] in
theorem coords_rotate [DecidableEq X] (q : Config X n) :
    D.coordinates (rotConfig r q) (rotConfig r V) =
      gaussianRotation r *ᵥ D.coordinates q V := by
  funext ⟨x, i⟩
  rw [gaussianRotation_apply]
  simp only [LiftChart.coordinates]
  change ((spinNoise D.strength)⁻¹ • Bg.spinProj (rotSpin r (V (D.parent x))) (r (q x)) :
    Amb n) i = r (WithLp.toLp 2 fun j =>
      ((spinNoise D.strength)⁻¹ • Bg.spinProj (V (D.parent x)) (q x) : Amb n) j) i
  rw [proj_rotate, ← map_smul]

end SigmaModel.LiftUncut


