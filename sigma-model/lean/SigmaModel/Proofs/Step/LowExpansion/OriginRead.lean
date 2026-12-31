module

public import SigmaModel.Proofs.Step.LowExpansion.DefectRead
public import SigmaModel.Proofs.Exp.LocalTerms.LocalSums

/-! Geometry of weighted origins in the local exponent (L2040–L2048). -/

public section

namespace SigmaModel.LowExpansionAux

open Classical ExpCentreMean FarPrediction

variable {n : ℕ} {X₀ : StepData} {Y : Lattice} {B : Finset Lattice} {V : Config Lattice n}
local notation "X" => X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩
local notation "I" => X₀.shortIn n
variable (Z : (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩).free B ∅ × Fin n → ℝ)
  (D : SampleContext (X₀ := X₀) (B := B) (Y := Y) (V := V) Z)
local notation "st" => StepOn.calmState (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩) B V Z
variable (h : FormalInput.PathValues (X₀.shortIn n) (readLegs X₀ Y V (B := B) Z) X₀.eps)
  (ho : wide X₀.g Periods.plane X₀.M 2 {Y} ⊆ Periods.plane.ball X₀.M' Y)
local notation "centre" => X₀.g.blockPlace Y

include D h ho in
theorem origin_fine (e : EdgeOf Lattice) (he : endWeight (X).g (X).T (X).T' e Y ≠ 0) :
    PlaceWithin (X).T ((X).M/20 : ℝ) centre ((X).T.bondPlace e) ∧ e ∈ (X).edges B := by
  have D' := sample_readout Z D h Y ho (st).q
  have he' := ExpLocalTerms.fine_weight_row X e Y 0 he
  change (X).T.blockOf (X).g (X).T' e.1 = Y ∨
    (X).T.blockOf (X).g (X).T' ((X).T.tip e) = Y at he'
  have hh : PlaceWithin (X).T ((X).M/20 : ℝ) centre ((X).T.bondPlace e) := by
    rcases he' with hb | ht
    · have hp := site_parent_within D'.lawful D'.coarse e.1
      rw [hb] at hp
      exact (hp.symm.trans (fine_base_within e)).mono
          (by linarith [D.stepScale,Nat.cast_nonneg (α := ℝ) (X).g.side])
    · have hp := site_parent_within D'.lawful D'.coarse ((X).T.tip e)
      rw [ht] at hp
      exact (hp.symm.trans (fine_tip_within e)).mono
          (by linarith [D.stepScale,Nat.cast_nonneg (α := ℝ) (X).g.side])
  exact ⟨hh,D'.fine_selected (hh.mono (by linarith [Nat.cast_nonneg (α := ℝ) (X).M]))⟩

include D h ho in
theorem origin_coarse (e : EdgeOf Lattice) (he : coarseEndWeight (X).T' e Y ≠ 0) :
    PlaceWithin (X).T ((X).M/40 : ℝ) centre ((X).g.coarsePlace (e.1,e.2)) ∧
      e ∈ (X).T'.bondsIn B := by
  have D' := sample_readout Z D h Y ho (st).q
  have he' : e.1 = Y ∨ (X).T'.tip e = Y := by
    by_contra! hn
    exact he (by simp [coarseEndWeight,hn.1,hn.2])
  have hcap : (X₀.g.side:ℝ) ≤ (X₀.M:ℝ)/40 := by
    linarith [D.scale,Nat.cast_nonneg (α := ℝ) X₀.g.side]
  have hh : PlaceWithin (X).T ((X).M/40 : ℝ) centre ((X).g.coarsePlace (e.1,e.2)) := by
    rcases he' with hb | ht
    · have hp := coarse_base_within (T := (X).T) (T' := (X).T') D'.lawful e
      rw [hb] at hp ⊢
      exact hp.mono hcap
    · have hp := coarse_tip_within D'.lawful D'.coarse e
      rw [ht] at hp
      exact hp.mono hcap
  exact ⟨hh,coarse_edge_of_close X _ Y D'.lawful D'.coarse D'.region
    (by linarith [D.stepScale,Nat.cast_nonneg (α := ℝ) (X).g.side]) (hh.mono
        (by linarith [Nat.cast_nonneg (α := ℝ) (X).M]))⟩

include D h ho in
theorem origin_corner (a : Lattice) (ha : cornerWeight (X).T' a Y ≠ 0) :
    PlaceWithin (X).T ((X).M/20 : ℝ) centre ((X).g.plaquettePlace a) ∧
      a ∈ (X).T'.plaquettesIn B := by
  have D' := sample_readout Z D h Y ho (st).q
  have he : Y = a ∨ Y = a+(X).T'.step 0 ∨ Y = a+(X).T'.step 1 ∨
      Y = a+(X).T'.step 0+(X).T'.step 1 := by
    by_contra! hn
    exact ha (by simp [cornerWeight,Ne.symm hn.1,Ne.symm hn.2.1,
      Ne.symm hn.2.2.1,Ne.symm hn.2.2.2])
  have hh : PlaceWithin (X).T (5*((X).g.side:ℝ)) ((X).g.plaquettePlace a) centre :=
    corner_within X D'.lawful D'.coarse a Y he
  have hh' := hh.symm.mono (show 5*((X).g.side:ℝ) ≤ (X).M/20 by
    linarith [D.stepScale,Nat.cast_nonneg (α := ℝ) (X).g.side])
  exact ⟨hh',endpoint_plaquette_mem Z D h Y ho a hh'⟩

include D h ho in
theorem origin_site (x : Lattice) (hx : (I).parent x = Y) :
    x ∈ (X).free B ∅ := by
  have D' := sample_readout Z D h Y ho (st).q
  have hp := site_parent_within D'.lawful D'.coarse x
  change PlaceWithin (X).T (X₀.g.side:ℝ) ((X).T.sitePlace x)
    ((X).g.blockPlace ((I).parent x)) at hp
  rw [hx] at hp
  exact free_of_close X _ Y D'.lawful D'.coarse D'.region D'.far
    (by linarith [D.stepScale,Nat.cast_nonneg (α := ℝ) (X).g.side])
    (hp.symm.mono (by
      change (X₀.g.side:ℝ) ≤ X₀.M/2
      linarith [D.scale,Nat.cast_nonneg (α := ℝ) X₀.g.side]))

end SigmaModel.LowExpansionAux
