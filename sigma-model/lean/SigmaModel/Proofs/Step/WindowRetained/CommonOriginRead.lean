module

public import SigmaModel.Proofs.Step.LowExpansion.DefectRead
public import SigmaModel.Proofs.Exp.LocalTerms.LocalSums

/-! Common-pole geometry of weighted inner origins, LowWindowRetainedBound (L2040–L2048).
Adapted from this repository's LowExpansion.OriginRead. -/

public section

namespace SigmaModel.WindowRetained.CommonRead

open Classical ExpCentreMean FarPrediction LowExpansionAux

variable {n : ℕ} {X₀ : StepData} {Y o₀ : Lattice} {B : Finset Lattice} {V : Config Lattice n}
local notation "X" => X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩
local notation "I" => X₀.shortIn n
variable (Z : (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩).free B ∅ × Fin n → ℝ)
  (D : SampleContext (X₀ := X₀) (B := B) (Y := Y) (V := V) Z)
local notation "st" => StepOn.calmState (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩) B V Z
variable (h : FormalInput.PathValues (X₀.shortIn n) (readLegs X₀ Y V (B := B) Z) X₀.eps)
  (ho : wide X₀.g Periods.plane X₀.M 2 {o₀} ⊆ Periods.plane.ball X₀.M' Y)
local notation "centre" => X₀.g.blockPlace o₀

include D h ho in
theorem origin_fine (e : EdgeOf Lattice) (he : endWeight (X).g (X).T (X).T' e o₀ ≠ 0) :
    PlaceWithin (X).T ((X).M/20 : ℝ) centre ((X).T.bondPlace e) ∧ e ∈ (X).edges B := by
  have D' := sample_readout Z D h o₀ ho (st).q
  have he' := ExpLocalTerms.fine_weight_row X e o₀ 0 he
  change (X).T.blockOf (X).g (X).T' e.1 = o₀ ∨
    (X).T.blockOf (X).g (X).T' ((X).T.tip e) = o₀ at he'
  have hh : PlaceWithin (X).T ((X).M/20 : ℝ) centre ((X).T.bondPlace e) := by
    rcases he' with hb | ht
    · have hp := site_parent_within D'.lawful D'.coarse e.1
      rw [hb] at hp
      exact (hp.symm.trans (fine_base_within e)).mono (by
        linarith [D.stepScale,Nat.cast_nonneg (α := ℝ) (X).g.side])
    · have hp := site_parent_within D'.lawful D'.coarse ((X).T.tip e)
      rw [ht] at hp
      exact (hp.symm.trans (fine_tip_within e)).mono (by
        linarith [D.stepScale,Nat.cast_nonneg (α := ℝ) (X).g.side])
  exact ⟨hh,D'.fine_selected (hh.mono (by linarith [Nat.cast_nonneg (α := ℝ) (X).M]))⟩

include D h ho in
theorem origin_coarse (e : EdgeOf Lattice) (he : coarseEndWeight (X).T' e o₀ ≠ 0) :
    PlaceWithin (X).T ((X).M/40 : ℝ) centre ((X).g.coarsePlace (e.1,e.2)) ∧
      e ∈ (X).T'.bondsIn B := by
  have D' := sample_readout Z D h o₀ ho (st).q
  have he' : e.1 = o₀ ∨ (X).T'.tip e = o₀ := by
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
  exact ⟨hh,coarse_edge_of_close X _ o₀ D'.lawful D'.coarse D'.region
    (by linarith [D.stepScale,Nat.cast_nonneg (α := ℝ) (X).g.side])
    (hh.mono (by linarith [Nat.cast_nonneg (α := ℝ) (X).M]))⟩

include D h ho in
theorem origin_corner (a : Lattice) (ha : cornerWeight (X).T' a o₀ ≠ 0) :
    PlaceWithin (X).T ((X).M/20 : ℝ) centre ((X).g.plaquettePlace a) ∧
      a ∈ (X).T'.plaquettesIn B := by
  have D' := sample_readout Z D h o₀ ho (st).q
  have he : o₀ = a ∨ o₀ = a+(X).T'.step 0 ∨ o₀ = a+(X).T'.step 1 ∨
      o₀ = a+(X).T'.step 0+(X).T'.step 1 := by
    by_contra! hn
    exact ha (by simp [cornerWeight,Ne.symm hn.1,Ne.symm hn.2.1,
      Ne.symm hn.2.2.1,Ne.symm hn.2.2.2])
  have hh : PlaceWithin (X).T (5*((X).g.side:ℝ)) ((X).g.plaquettePlace a) centre :=
    corner_within X D'.lawful D'.coarse a o₀ he
  have hh' := hh.symm.mono (show 5*((X).g.side:ℝ) ≤ (X).M/20 by
    linarith [D.stepScale,Nat.cast_nonneg (α := ℝ) (X).g.side])
  exact ⟨hh',endpoint_plaquette_mem Z D h o₀ ho a hh'⟩

include D h ho in
theorem origin_site (x : Lattice) (hx : (I).parent x = o₀) :
    x ∈ (X).free B ∅ := by
  have D' := sample_readout Z D h o₀ ho (st).q
  have hp := site_parent_within D'.lawful D'.coarse x
  change PlaceWithin (X).T (X₀.g.side:ℝ) ((X).T.sitePlace x)
    ((X).g.blockPlace ((I).parent x)) at hp
  rw [hx] at hp
  exact free_of_close X _ o₀ D'.lawful D'.coarse D'.region D'.far
    (by linarith [D.stepScale,Nat.cast_nonneg (α := ℝ) (X).g.side])
    (hp.symm.mono (by
      change (X₀.g.side:ℝ) ≤ X₀.M/2
      linarith [D.scale,Nat.cast_nonneg (α := ℝ) X₀.g.side]))

end SigmaModel.WindowRetained.CommonRead
