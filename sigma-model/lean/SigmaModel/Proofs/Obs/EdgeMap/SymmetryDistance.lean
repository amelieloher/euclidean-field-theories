module

public import SigmaModel.Proofs.Obs.EdgeMap.TurnGeometry
public import SigmaModel.Proofs.Obs.EdgeMap.RawEstimates

/-! Distances under square symmetries and edge-base changes, L982–L984. -/

public section

open scoped Matrix

namespace SigmaModel.ObsEdgeMap

open ObsEdgeLift

theorem centreDist_turn (g : StepGrid) (x Y : Lattice) :
    g.centreDist (g.turn x) (quarterTurn Y) = g.centreDist x Y := by
  unfold StepGrid.centreDist StepGrid.centre
  rw [← quarter_mat]
  congr 1
  simp [StepGrid.turn,StepGrid.twiceCentre,quarterTurn]
  ring

theorem centreDist_swap (g : StepGrid) (x Y : Lattice) :
    g.swapGrid.centreDist (swapAxes x) (swapAxes Y) = g.centreDist x Y := by
  unfold StepGrid.centreDist StepGrid.centre
  rw [StepGrid.swapGrid_mulVec,StepGrid.twiceCentre_swap,StepGrid.twiceCentre_swap]
  simp [swapAxes,add_comm]

theorem turn_edge_distance (g : StepGrid) (hg : g.IsLawful) (e f : EdgeOf Lattice) :
    g.centreDist e.1 f.1/g.side ≤
      g.centreDist ((edgeTurn g.offset).equiv e).1 (turnEdge f).1/g.side+2 := by
  let x := g.turn e.1
  let Y := quarterTurn f.1
  have he : ((edgeTurn g.offset).equiv e).1 = x+shift e.2 := by
    simp only [edgeTurn_apply,turnEdge_eq,x,StepGrid.turn]
    abel
  have hf : (turnEdge f).1 = Y+shift f.2 := by simp [turnEdge_eq,Y]
  have hshift (i : Fin 2) : euclNorm (shift i) ≤ 1 := by
    fin_cases i <;> norm_num [shift,euclNorm,unitStep]
  have h1 := fine_triangle hg x (x+shift e.2) Y
  rw [show x-(x+shift e.2) = -shift e.2 by abel,ObsTorus.euclNorm_neg] at h1
  have h2 := coarse_triangle hg (x+shift e.2) (Y+shift f.2) Y
  rw [add_sub_cancel_left] at h2
  have hL : (1:ℝ) ≤ g.side := by exact_mod_cast hg.side_pos
  have h3 : euclNorm (shift e.2)/g.side ≤ 1 :=
    (div_le_one (by linarith : (0:ℝ)<g.side)).mpr ((hshift _).trans hL)
  rw [he,hf]
  change g.centreDist e.1 f.1/g.side ≤ _
  have h := centreDist_turn g e.1 f.1
  change g.centreDist x Y = _ at h
  rw [← h]
  linarith only [h1,h2,h3,hshift f.2]

theorem turn_edge_exp (g : StepGrid) (hg : g.IsLawful) {a : ℝ} (ha : 0 ≤ a)
    (e f : EdgeOf Lattice) :
    Real.exp (-a*(g.centreDist ((edgeTurn g.offset).equiv e).1 (turnEdge f).1/g.side)) ≤
      Real.exp (2*a)*Real.exp (-a*(g.centreDist e.1 f.1/g.side)) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith only [mul_le_mul_of_nonneg_left (turn_edge_distance g hg e f) ha]

end SigmaModel.ObsEdgeMap
