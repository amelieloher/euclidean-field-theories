module

public import SigmaModel.Proofs.Lift.UncutEquivariance.ChartProjection
public import SigmaModel.Proofs.Spin.Output.ChartRotation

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
theorem read_rotate [DecidableEq X] (hg : 0 ≤ spinNoise D.strength)
    (hs : 0 < Real.log D.strength ^ 3)
    (hsmall : spinNoise D.strength * (2 * (Real.log D.strength ^ 3) ^ 20) < 1) :
    D.read (rotConfig r V) (gaussianRotation r *ᵥ z) =
      rotConfig r (D.read V z) := by
  funext x
  apply Subtype.ext
  let e := V (D.parent x)
  let σ := Real.log D.strength ^ 3
  let g := spinNoise D.strength
  let u := spinChartProject e z x
  let v := spinChartProject (rotSpin r e) (gaussianRotation r *ᵥ z) x
  change (spinChartPoint (rotSpin r e) g σ v : Amb n) = r (spinChartPoint e g σ u)
  rw [(chart_point_graph (rotSpin r e) hg hs hsmall).1 v,
    (chart_point_graph e hg hs hsmall).1 u]
  exact graph_rotate r e _ _ (chart_clip_rotate r e σ z x) g

omit [Fintype Y] in
theorem clip_rotate [DecidableEq X] (x : X) :
    D.clip (rotConfig r V) (gaussianRotation r *ᵥ z) x = r (D.clip V z x) :=
  chart_clip_rotate r (V (D.parent x)) _ z x

end SigmaModel.LiftUncut
