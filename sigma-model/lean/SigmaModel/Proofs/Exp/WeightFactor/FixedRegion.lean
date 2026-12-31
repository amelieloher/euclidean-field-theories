module

public import SigmaModel.Proofs.Exp.WeightFactor.ReadGeometry

/-! # Geometry fixed before the input tolerance (L7055–L7073). -/

public section

namespace SigmaModel.WeightFactor

variable {𝕜 𝕜' : Type} [RCLike 𝕜] [RCLike 𝕜'] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G']

/-- All finite indexing sets of the factors are fixed by the periods, grid and length scale. -/
structure RegionalAgreement (X : StepOn 𝕜 n G G') (Y : StepOn 𝕜' n G G') : Prop where
  grid : X.g = Y.g
  fine : X.T = Y.T
  coarse : X.T' = Y.T'
  scale : X.M = Y.M

namespace RegionalAgreement

variable {X : StepOn 𝕜 n G G'} {Y : StepOn 𝕜' n G G'} (h : RegionalAgreement X Y)

include h

theorem sites (B : Finset G') : X.sites B = Y.sites B := by
  simp only [StepOn.sites,h.grid,h.fine,h.coarse]

theorem edges (B : Finset G') : X.edges B = Y.edges B := by
  simp only [StepOn.edges,h.sites,h.fine]

theorem near (m : Finset (Mark G G')) (t : ℝ) (a : Lattice) :
    X.Near m t a ↔ Y.Near m t a := by
  simp only [StepOn.Near,h.grid,h.fine,h.coarse,h.scale]

theorem fixed (B : Finset G') (m : Finset (Mark G G')) : X.fixed B m = Y.fixed B m := by
  classical
  simp only [StepOn.fixed,h.sites,h.near,h.fine]

theorem free (B : Finset G') (m : Finset (Mark G G')) : X.free B m = Y.free B m := by
  classical
  simp only [StepOn.free,h.sites,h.near,h.fine]

theorem rows (B : Finset G') (m : Finset (Mark G G')) : X.rows B m = Y.rows B m := by
  classical
  simp only [StepOn.rows,h.edges,h.near,h.grid,h.fine,h.coarse]

theorem place (l : StepLabel G G') : X.place l = Y.place l := by
  classical
  cases l with
  | prof a => cases a <;> simp only [StepOn.place,h.grid,h.fine,h.coarse]
  | _ => simp only [StepOn.place,h.grid,h.fine,h.coarse]

theorem supp (l : StepLabel G G') : X.supp l = Y.supp l := by
  simp only [StepOn.supp,h.grid,h.coarse,h.scale,h.place]

theorem support (C : Finset (StepLabel G G')) :
    X.selections.support C = Y.selections.support C := by
  classical
  change Bg.Polymer.supportUnion X.supp C = Bg.Polymer.supportUnion Y.supp C
  rw [funext h.supp]

theorem freeIn (s : StepState n G G') (R : Finset G') :
    X.freeIn s R = Y.freeIn s R := by
  classical
  simp only [StepOn.freeIn,h.free,h.sites]

theorem drawn (B : Finset G') (m : Finset (Mark G G')) :
    X.drawn B m = Y.drawn B m := by
  classical
  simp only [StepOn.drawn,h.near,h.grid,h.coarse]

theorem parent (V : Config G' n) : X.parent V = Y.parent V := by
  funext x
  change V (X.T.blockOf X.g X.T' x) = V (Y.T.blockOf Y.g Y.T' x)
  rw [h.grid,h.fine,h.coarse]

theorem range : X.range = Y.range := by
  simp only [StepData.range,h.scale]

end RegionalAgreement

end SigmaModel.WeightFactor
