module

public import SigmaModel.Proofs.Step.LowExpansion.Readout
public import SigmaModel.Proofs.Exp.Region.Plaquettes

/-! The plaquette corner bound in the PlaceWithin distance used for the short readout
(L2040–L2048); adapted from this project's Exp/Region/Plaquettes.lean. -/

public section

namespace SigmaModel.LowExpansionAux

open ExpCentreMean

theorem corner_within {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    (X : StepOn ℝ n G G') (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (Y Z : G') (hz : Z = Y ∨ Z = Y+X.T'.step 0 ∨ Z = Y+X.T'.step 1 ∨
      Z = Y+X.T'.step 0+X.T'.step 1) :
    PlaceWithin X.T (5*(X.g.side:ℝ)) (X.g.plaquettePlace (X.T'.lift Y))
      (X.g.blockPlace (X.T'.lift Z)) := by
  have hbase : PlaceWithin X.T X.g.side (X.g.plaquettePlace (X.T'.lift Y))
      (X.g.blockPlace (X.T'.lift Y)) :=
    PlaceWithin.of_plane (EnergyLowerAt.plaquette_base_dist X.g hg _)
  have hstep (W : G') (j : Fin 2) : PlaceWithin X.T (2*(X.g.side:ℝ))
      (X.g.blockPlace (X.T'.lift W)) (X.g.blockPlace (X.T'.lift (W+X.T'.step j))) := by
    have h₁ := (coarse_base_within (T := X.T) (T' := X.T') hg (W,j)).trans
      (coarse_tip_within hg hc (W,j)).symm
    exact h₁.mono (by ring_nf; rfl)
  have hside := Nat.cast_nonneg (α := ℝ) X.g.side
  rcases hz with rfl | rfl | rfl | rfl
  · exact hbase.mono (by linarith)
  · exact (hbase.trans (hstep Y 0)).mono (by linarith)
  · exact (hbase.trans (hstep Y 1)).mono (by linarith)
  · exact ((hbase.trans (hstep Y 0)).trans (hstep (Y+X.T'.step 0) 1)).mono (by linarith)

end SigmaModel.LowExpansionAux
