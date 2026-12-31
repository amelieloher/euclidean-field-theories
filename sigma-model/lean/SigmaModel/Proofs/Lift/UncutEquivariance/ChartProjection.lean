module

public import SigmaModel.Defs.Lift.Chart
public import SigmaModel.Proofs.Spin.Output.GaussianRotation

/-! Rotation of the parent chart and polynomial covariance for L4014. -/

public section

open scoped Matrix RealInnerProductSpace
open Matrix
namespace SigmaModel.LiftUncut

open SpinOutput

variable {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ}
variable (D : LiftChart X Y n) (r : Amb n ≃ₗᵢ[ℝ] Amb n)
variable (V : Config Y n) (z : LiftChart.Coord X n → ℝ)

theorem proj_rotate (e : Sph n) (u : Amb n) :
    Bg.spinProj (rotSpin r e) (r u) = r (Bg.spinProj e u) := by
  simp [Bg.spinProj, rotSpin, r.inner_map_map]

omit [Fintype Y] in
theorem project_rotate [DecidableEq X] (e : Sph n) (x : X) :
    (spinChartProject (rotSpin r e) (gaussianRotation r *ᵥ z) x : Amb n) =
      r (spinChartProject e z x : Amb n) := by
  change Bg.spinProj (rotSpin r e) (WithLp.toLp 2 fun i =>
    (gaussianRotation r *ᵥ z) (x, i)) = _
  have h : (WithLp.toLp 2 fun i => (gaussianRotation r *ᵥ z) (x, i) : Amb n) =
      r (WithLp.toLp 2 fun i => z (x, i)) := by
    ext i
    exact gaussianRotation_apply r z x i
  rw [h, proj_rotate]
  rfl

/-- The ambient graph is equivariant before any clipping. -/
theorem graph_rotate (e : Sph n) (u : Bg.SpinTangent e)
    (v : Bg.SpinTangent (rotSpin r e)) (h : (v : Amb n) = r (u : Amb n)) (g : ℝ) :
    Bg.spinGraphChart (rotSpin r e) (g • v) = r (Bg.spinGraphChart e (g • u)) := by
  have hn : ‖v‖ = ‖u‖ := by
    change ‖(v : Amb n)‖ = ‖(u : Amb n)‖
    rw [h, r.norm_map]
  simp only [Bg.spinGraphChart, norm_smul, hn, Submodule.coe_smul_of_tower,
    map_add, map_smul, h]
  rfl

end SigmaModel.LiftUncut
