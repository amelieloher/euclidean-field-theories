module

public import SigmaModel.Statements.Exp.Prediction
import SigmaModel.Proofs.Obs.TorusStep.Grid
import SigmaModel.Proofs.Obs.Grid.IndexSpread
import SigmaModel.Proofs.Obs.Fold.BlockSupport
import SigmaModel.Proofs.Loc.SiteSums.Geometry

/-! Distances for the polynomial predictor weights in `FarPrediction` (L1395–L1402). -/

public section

namespace SigmaModel.FarPrediction

open scoped Matrix

variable {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    {T : Periods G} {T' : Periods G'} {g : StepGrid}

theorem site_parent (hg : g.IsLawful) (hc : T.IsCoarse g T') {o : G'} {x : G}
    (hx : x ∈ sitesOf g T T' {o}) : T'.proj (g.index (T.lift x)) = o := by
  classical
  obtain ⟨Y, hY, hx⟩ := Finset.mem_biUnion.mp hx
  have he : Y = o := Finset.mem_singleton.mp hY
  subst Y
  obtain ⟨k, hk, hx⟩ := Finset.mem_image.mp hx
  have hp : T.proj (T.lift x - (g.mat *ᵥ T'.lift o + k)) = 0 := by
    rw [map_sub, T.proj_lift, ← Periods.siteOf, hx, sub_self]
  obtain ⟨p, hp, h⟩ := (hc _).mp hp
  have he : T.lift x = k + g.mat *ᵥ (T'.lift o + p) := by
    rw [Matrix.mulVec_add, ← h]
    abel
  rw [he, hg.index_add, (ObsFold.mem_block hg _).mp hk, zero_add, map_add,
    T'.proj_lift, hp, add_zero]

/-- The anchored polynomial weight is controlled by the same distance as the planar predictor. -/
theorem graphDist_pred_bound (hg : g.IsLawful) {x : Lattice} {o : G'}
    (hx : T'.proj (g.index x) = o) (Y : Lattice) :
    (T'.graphDist (T'.proj Y) o : ℝ) ≤ 8 * (1 + g.centreDist x Y / g.side) := by
  have hproj : T'.proj (g.index x - Y) = o - T'.proj Y := by rw [map_sub, hx]
  have hr := LocSiteSums.graphDist_le_of_proj T' hproj
  have hpos : (0 : ℝ) < g.side := by exact_mod_cast hg.side_pos
  have hindex : g.index (g.mat *ᵥ Y) = Y := by
    simpa [hg.origin] using hg.index_add 0 Y
  have hspread := (IndexSpread.proof g hg x (g.mat *ᵥ Y)).1
  rw [hindex] at hspread
  have hd := ObsTorus.base_displacement hg x Y
  have hcast : (T'.graphDist (T'.proj Y) o : ℝ) ≤ stepNorm (g.index x - Y) := by
    exact_mod_cast hr
  have hdiv := div_le_div_of_nonneg_right hd hpos.le
  rw [add_div, div_self hpos.ne'] at hdiv
  have hnon : 0 ≤ g.centreDist x Y / g.side := by
    unfold StepGrid.centreDist
    positivity
  linarith

end SigmaModel.FarPrediction
