module

public import SigmaModel.Proofs.Grad.StripMass.Input

/-!
# `GradStripFold`
Folding of the products and of the periodic diagonal addition (P2:L3230–3232): the fold of the
plane push is the push of the folds on both grids, and a diagonal that depends only on the
coarse site folds to the same diagonal on the torus.
-/

public section

namespace SigmaModel

open Compact SigmaModel.Grad SigmaModel.Pred
open scoped Matrix

theorem GradStripFold.proof : GradStripFold.Stmt := by
  intro a B A D α rate aW BW Bp ha _ _ _ _ _ haW _ _
  refine ⟨1, one_pos, fun s hs _ => ⟨2, le_rfl, ?_⟩⟩
  intro g gb φ K Kb C Cb W Wb _ h
  have hcut := GradStripFold.cut_data ha hs haW h
  have href := GradStripFold.reference_data ha haW h
  obtain ⟨-, hL, -, -, hg, hgb, -⟩ := h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hP⟩ := hg
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hPb⟩ := hgb
  constructor
  · rw [href.fold_push g.L, hPb]
  · intro δ
    rw [GradStripFold.fold_add_diagonal (planeWeightPush g.L (g.liftP φ C) W)
      (hcut.summable_push g.L) (fun Y => δ Y Y), hcut.fold_push g.L, hP]

end SigmaModel

end
