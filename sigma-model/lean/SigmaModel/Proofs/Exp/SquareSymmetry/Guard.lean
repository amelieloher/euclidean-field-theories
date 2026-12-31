module

public import SigmaModel.Proofs.Exp.SquareSymmetry.Region

/-! The selection support and walk-series guard in WeightSquareSymmetry (L1471, L1485–L1487). -/

public section

open Classical
namespace SigmaModel.ExpSquareSymmetry

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (X : StepOn 𝕜 n Lattice Lattice)
  (h : Bool × Bool × Bool)

-- Use classical equality for the finite images in the label formulas.
noncomputable local instance : DecidableEq Lattice := Classical.decEq _
noncomputable local instance : DecidableEq (EdgeOf Lattice) :=
  Classical.decEq _

theorem supportUnion_sym (hT : X.T = Periods.plane) (hT' : X.T' = Periods.plane)
    (hg : X.g.IsLawful) (ha : Admitted X.g h) (C : Finset (StepLabel Lattice Lattice)) :
    Bg.Polymer.supportUnion X.supp (C.image (symLabel X.g h)) =
      regionMap h (Bg.Polymer.supportUnion X.supp C) := by
  ext x
  rw [regionMap, Finset.mem_map]
  simp only [Bg.Polymer.supportUnion, Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨l,⟨j,hj,rfl⟩,hx⟩
    rw [supp_sym X h hT hT' hg ha] at hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨y,⟨j,hj,hy⟩,rfl⟩
  · rintro ⟨y,⟨j,hj,hy⟩,rfl⟩
    refine ⟨_, ⟨j,hj,rfl⟩, ?_⟩
    rw [supp_sym X h hT hT' hg ha]
    exact Finset.mem_image_of_mem _ hy

theorem coarse_diff_norm (h : Bool × Bool × Bool) {n : ℕ} (V : Config Lattice n)
    (e : EdgeOf Lattice) :
    ‖Periods.plane.diff V (symEdge h e)‖ =
      ‖Periods.plane.diff (fun Y => V (symMap h Y)) e‖ := by
  unfold Periods.diff
  rcases coarse_endpoints h e with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · simp [ha,hb]
  · simp [ha,hb,norm_sub_rev]

theorem goodOutput_sym (hT : X.T = Periods.plane) (hT' : X.T' = Periods.plane)
    (hg : X.g.IsLawful) (ha : Admitted X.g h) (C : Finset (StepLabel Lattice Lattice))
    (V : Config Lattice n) :
    X.GoodOutput (C.image (symLabel X.g h)) V ↔ X.GoodOutput C (fun Y => V (symMap h Y)) := by
  have hs (l : StepLabel Lattice Lattice) :
      X.supp (symLabel X.g h l) = (X.supp l).map (coarseSite h).toEmbedding := by
    rw [supp_sym X h hT hT' hg ha, Finset.map_eq_image]
    rfl
  have he (l : StepLabel Lattice Lattice) (f : EdgeOf Lattice) :
      symEdge h f ∈ X.T'.bondsIn (X.supp (symLabel X.g h l)) ↔
        f ∈ X.T'.bondsIn (X.supp l) := by
    rw [hT', hs, bondsIn_map (v := coarseSite h) (b := coarseBond h) (coarse_endpoints h)]
    change coarseBond h f ∈ _ ↔ _
    simp
  have hm (f : EdgeOf Lattice) :
      Sum.inr (Sum.inr (symEdge h f)) ∈ StepOn.patternOf (C.image (symLabel X.g h)) ↔
        Sum.inr (Sum.inr f) ∈ StepOn.patternOf C := by
    rw [pattern_sym]
    change markEquiv X.g h (Sum.inr (Sum.inr f)) ∈ _ ↔ _
    simp
  constructor
  · intro H l hl f hf hn
    have h' := H (symLabel X.g h l) (Finset.mem_image_of_mem _ hl) (symEdge h f)
      ((he l f).2 hf) (fun hh => hn ((hm f).1 hh))
    rwa [hT', coarse_diff_norm, ← hT'] at h'
  · intro H l hl f hf hn
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hl
    obtain ⟨f, rfl⟩ := (coarseBond h).surjective f
    change symEdge h f ∈ _ at hf
    change Sum.inr (Sum.inr (symEdge h f)) ∉ _ at hn
    have h' := H j hj f ((he j f).1 hf) (fun hh => hn ((hm f).2 hh))
    rw [hT', ← coarse_diff_norm, ← hT'] at h'
    exact h'

end SigmaModel.ExpSquareSymmetry
