module

public import SigmaModel.Proofs.Exp.SquareSymmetry.Region

/-! Regional coordinate equivalences in WeightSquareSymmetry (L1232–L1241, L1333, L1752). -/

@[expose] public section

open scoped Matrix
open Classical

namespace SigmaModel.ExpSquareSymmetry

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

/-- Plane grids on which the chosen square action is compatible. -/
structure PlaneSymmetry (X : StepOn 𝕜 n Lattice Lattice) (h : Bool × Bool × Bool) : Prop where
  grid : X.g.IsLawful
  compatible : Admitted X.g h
  fine : X.T = Periods.plane
  coarse : X.T' = Periods.plane

namespace PlaneSymmetry

variable {X : StepOn 𝕜 n Lattice Lattice} {h : Bool × Bool × Bool}
  (H : PlaneSymmetry X h)

include H

theorem rowPlace_sym (r : RowOf Lattice ⊕ Lattice) :
    rowPlace X.g X.T X.T' (Sum.map Prod.snd id (rowEquiv X.g h r)) =
      placeMap X.g h (rowPlace X.g X.T X.T' (Sum.map Prod.snd id r)) := by
  rw [H.fine,H.coarse]
  rcases r with ⟨i,e⟩ | Y
  · exact fine_edgePlace_sym X.g h e
  · exact blockPlace_sym X.g h H.compatible Y

theorem near (m : Finset (Mark Lattice Lattice)) (t : ℝ) (a : Lattice) :
    X.Near (marksMap X h m) t (placeMap X.g h a) ↔ X.Near m t a := by
  unfold StepOn.Near marksMap
  rw [H.fine,H.coarse]
  exact near_sym X.g h H.compatible m _ a

theorem rows (B : Finset Lattice) (m : Finset (Mark Lattice Lattice)) :
    X.rows (regionMap h B) (marksMap X h m) =
      (X.rows B m).map (rowEquiv X.g h).toEmbedding := by
  classical
  unfold StepOn.rows
  ext r
  obtain ⟨r,rfl⟩ := (rowEquiv X.g h).surjective r
  simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply, Finset.mem_filter,
    H.rowPlace_sym, H.near]
  rw [and_congr_left_iff]
  intro _
  rcases r with ⟨i,e⟩ | Y
  · change Sum.inl (i,fineBond X.g h e) ∈ _ ↔ _
    simp [edges_sym X h H.grid H.compatible H.fine H.coarse]
  · change Sum.inr (coarseSite h Y) ∈ _ ↔ _
    simp [regionMap]

theorem drawn (B : Finset Lattice) (m : Finset (Mark Lattice Lattice)) :
    X.drawn (regionMap h B) (marksMap X h m) =
      (X.drawn B m).map (coarseSite h).toEmbedding := by
  classical
  unfold StepOn.drawn
  ext Y
  obtain ⟨Y,rfl⟩ := (coarseSite h).surjective Y
  simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply, Finset.mem_filter]
  have he : X.g.blockPlace (X.T'.lift (coarseSite h Y)) =
      placeMap X.g h (X.g.blockPlace (X.T'.lift Y)) := by
    rw [H.coarse]
    exact blockPlace_sym X.g h H.compatible Y
  rw [he, H.near]
  simp [regionMap]

theorem coarseBonds (B : Finset Lattice) :
    X.T'.bondsIn (regionMap h B) = (X.T'.bondsIn B).map (coarseBond h).toEmbedding := by
  rw [H.coarse,regionMap]
  exact bondsIn_map (coarse_endpoints h) B

theorem faces (B : Finset Lattice) :
    X.T'.plaquettesIn (regionMap h B) =
      (X.T'.plaquettesIn B).map (plaquetteEquiv h).toEmbedding := by
  rw [H.coarse,regionMap,plaquettesIn_sym]

omit H in
/-- A finite coordinate bijection induced by a bijection of its ambient set. -/
def finsetEquiv {I J : Type} (e : I ≃ J) (P : Finset I) (Q : Finset J)
    (he : Q = P.map e.toEmbedding) : P ≃ Q :=
  e.subtypeEquiv (fun x => by rw [he]; simp)

noncomputable def freeEquiv (B : Finset Lattice) (m : Finset (Mark Lattice Lattice)) :
    X.free B m ≃ X.free (regionMap h B) (marksMap X h m) :=
  finsetEquiv (fineSite X.g h) _ _ (free_sym X h H.grid H.compatible H.fine H.coarse B m)

noncomputable def fixedEquiv (B : Finset Lattice) (m : Finset (Mark Lattice Lattice)) :
    X.fixed B m ≃ X.fixed (regionMap h B) (marksMap X h m) :=
  finsetEquiv (fineSite X.g h) _ _ (fixed_sym X h H.grid H.compatible H.fine H.coarse B m)

noncomputable def rowsEquiv (B : Finset Lattice) (m : Finset (Mark Lattice Lattice)) :
    X.rows B m ≃ X.rows (regionMap h B) (marksMap X h m) :=
  finsetEquiv (rowEquiv X.g h) _ _ (H.rows B m)

noncomputable def drawnEquiv (B : Finset Lattice) (m : Finset (Mark Lattice Lattice)) :
    X.drawn B m ≃ X.drawn (regionMap h B) (marksMap X h m) :=
  finsetEquiv (coarseSite h) _ _ (H.drawn B m)

noncomputable def fineEdgeEquiv (B : Finset Lattice) :
    X.edges B ≃ X.edges (regionMap h B) :=
  finsetEquiv (fineBond X.g h) _ _ (edges_sym X h H.grid H.compatible H.fine H.coarse B)

noncomputable def coarseEdgeEquiv (B : Finset Lattice) :
    X.T'.bondsIn B ≃ X.T'.bondsIn (regionMap h B) :=
  finsetEquiv (coarseBond h) _ _ (H.coarseBonds B)

noncomputable def faceEquiv (B : Finset Lattice) :
    X.T'.plaquettesIn B ≃ X.T'.plaquettesIn (regionMap h B) :=
  finsetEquiv (plaquetteEquiv h) _ _ (H.faces B)

omit H in
def blockEquiv (B : Finset Lattice) : B ≃ regionMap h B :=
  finsetEquiv (coarseSite h) _ _ rfl

def offsetEquiv : X.g.block ≃ X.g.block :=
  (fineSite X.g h).subtypeEquiv (fun k => (block_mem_sym H.grid h H.compatible k).symm)

theorem parent (V : Config Lattice n) (x : Lattice) :
    X.parent V (X.g.symSite h x) = X.parent (fun Y => V (symMap h Y)) x := by
  unfold StepOn.parent
  rw [H.fine,H.coarse]
  exact congrArg V (index_sym H.grid h H.compatible x)

theorem turnSq (V q : Config Lattice n) (x : Lattice) :
    X.turnSq V q (X.g.symSite h x) =
      X.turnSq (fun Y => V (symMap h Y)) (fun y => q (X.g.symSite h y)) x := by
  simp only [StepOn.turnSq,H.parent]

theorem coord (V q : Config Lattice n) (x : Lattice) :
    X.coord V q (X.g.symSite h x) =
      X.coord (fun Y => V (symMap h Y)) (fun y => q (X.g.symSite h y)) x := by
  simp only [StepOn.coord,H.parent]

end PlaneSymmetry

end SigmaModel.ExpSquareSymmetry
