module

public import SigmaModel.Proofs.Exp.SquareSymmetry.Geometry

/-!
# Regional geometry for WeightSquareSymmetry (L1206–L1208, L1232–L1241, L1471, L1752).
-/

@[expose] public section

open scoped Matrix
open Classical

namespace SigmaModel.ExpSquareSymmetry

-- Use classical equality for the finite images in the label formulas.
noncomputable local instance : DecidableEq Lattice := Classical.decEq _
noncomputable local instance : DecidableEq (EdgeOf Lattice) :=
  Classical.decEq _

def markEquiv (g : StepGrid) (h : Bool × Bool × Bool) : Mark Lattice Lattice ≃
    Mark Lattice Lattice :=
  Equiv.sumCongr (fineBond g h) (Equiv.sumCongr (coarseSite h) (coarseBond h))

def rowEquiv (g : StepGrid) (h : Bool × Bool × Bool) : RowOf Lattice ⊕ Lattice ≃
    RowOf Lattice ⊕ Lattice :=
  Equiv.sumCongr ((Equiv.refl (Fin 2)).prodCongr (fineBond g h)) (coarseSite h)

def placeMap (g : StepGrid) (h : Bool × Bool × Bool) (a : Lattice) : Lattice :=
  symMap h a + 2 • centreShift g h

theorem placeMap_dist (g : StepGrid) (h : Bool × Bool × Bool) (a b : Lattice) :
    placeDist (placeMap g h a) (placeMap g h b) = placeDist a b := by
  unfold placeDist placeMap
  rw [add_sub_add_right_eq_sub, ← sym_sub, sym_norm]

theorem plane_placeDist (a b : Lattice) :
    Periods.plane.placeDist a b = placeDist a b := by
  have : Nonempty {z : Lattice // Periods.plane.proj z = 0} := ⟨⟨0,rfl⟩⟩
  have hz (z : {z : Lattice // Periods.plane.proj z = 0}) : (z : Lattice) = 0 := z.property
  unfold Periods.placeDist placeDist
  simp [hz]

theorem edgePlace_eq_sum (e : EdgeOf Lattice) :
    edgePlace e = e.1 + Periods.plane.tip e := by
  ext i
  change 2 * e.1 i + unitStep e.2 i = e.1 i + (e.1 i + unitStep e.2 i)
  ring

theorem edgePlace_sym (h : Bool × Bool × Bool) (e : EdgeOf Lattice) :
    edgePlace (symEdge h e) = symMap h (edgePlace e) := by
  rw [edgePlace_eq_sum, edgePlace_eq_sum, sym_add]
  rcases coarse_endpoints h e with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> rw [ha,hb]
  exact add_comm _ _

theorem fine_edgePlace_sym (g : StepGrid) (h : Bool × Bool × Bool) (e : EdgeOf Lattice) :
    edgePlace (g.symBond h e) = placeMap g h (edgePlace e) := by
  change edgePlace ((symEdge h e).1 + centreShift g h, (symEdge h e).2) = _
  have he (f : EdgeOf Lattice) (a : Lattice) :
      edgePlace (f.1 + a, f.2) = edgePlace f + 2 • a := by
    ext i
    change 2 * (f.1 i + a i) + unitStep f.2 i = 2 * f.1 i + unitStep f.2 i + 2 * a i
    ring
  rw [he, edgePlace_sym]
  rfl

theorem sitePlace_sym (g : StepGrid) (h : Bool × Bool × Bool) (x : Lattice) :
    Periods.plane.sitePlace (g.symSite h x) = placeMap g h (Periods.plane.sitePlace x) := by
  change 2 • (symMap h x + centreShift g h) = symMap h (2 • x) + 2 • centreShift g h
  rw [nsmul_add, two_nsmul, two_nsmul, two_nsmul, sym_add]

theorem blockPlace_sym (g : StepGrid) (h : Bool × Bool × Bool) (ha : Admitted g h)
    (Y : Lattice) :
    g.blockPlace (symMap h Y) = placeMap g h (g.blockPlace Y) := by
  change g.twiceCentre + 2 • (g.mat *ᵥ symMap h Y) =
    symMap h (g.twiceCentre + 2 • (g.mat *ᵥ Y)) + 2 • centreShift g h
  rw [mat_sym g h ha, sym_add, twice_centre_shift, two_nsmul, two_nsmul, sym_add]
  abel

theorem coarsePlace_sym (g : StepGrid) (h : Bool × Bool × Bool) (ha : Admitted g h)
    (e : EdgeOf Lattice) :
    g.coarsePlace (symEdge h e) = placeMap g h (g.coarsePlace e) := by
  change g.twiceCentre + g.mat *ᵥ edgePlace (symEdge h e) =
    symMap h (g.twiceCentre + g.mat *ᵥ edgePlace e) + 2 • centreShift g h
  rw [edgePlace_sym, mat_sym g h ha, sym_add, twice_centre_shift]
  abel

theorem markPlace_sym (g : StepGrid) (h : Bool × Bool × Bool) (ha : Admitted g h)
    (k : Mark Lattice Lattice) :
    markPlace g Periods.plane Periods.plane (markEquiv g h k) =
      placeMap g h (markPlace g Periods.plane Periods.plane k) := by
  rcases k with e | Y | f
  · exact fine_edgePlace_sym g h e
  · exact blockPlace_sym g h ha Y
  · exact coarsePlace_sym g h ha f

theorem near_sym (g : StepGrid) (h : Bool × Bool × Bool) (ha : Admitted g h)
    (m : Finset (Mark Lattice Lattice)) (r : ℝ) (a : Lattice) :
    IsNear g Periods.plane Periods.plane (m.map (markEquiv g h).toEmbedding) r
      (placeMap g h a) ↔ IsNear g Periods.plane Periods.plane m r a := by
  unfold IsNear
  constructor
  · rintro ⟨k,hk,hd⟩
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hk
    exact ⟨j,hj, by simpa only [Equiv.toEmbedding_apply, markPlace_sym g h ha,
      plane_placeDist, placeMap_dist] using hd⟩
  · rintro ⟨k,hk,hd⟩
    refine ⟨markEquiv g h k, Finset.mem_map.mpr ⟨k,hk,rfl⟩, ?_⟩
    rwa [markPlace_sym g h ha, plane_placeDist, placeMap_dist, ← plane_placeDist]

theorem block_mem_sym {g : StepGrid} (hg : g.IsLawful) (h : Bool × Bool × Bool)
    (ha : Admitted g h) (x : Lattice) : g.symSite h x ∈ g.block ↔ x ∈ g.block := by
  have hi : Function.Injective (symMap h) := (coarseSite h).injective
  have hz : symMap h 0 = 0 := by ext i; simp [sym_coord]
  simp only [ObsGrid.mem_block_iff_index hg, index_sym hg h ha]
  exact ⟨fun he => hi (he.trans hz.symm), fun he => he ▸ hz⟩

theorem sitesOf_sym {g : StepGrid} (hg : g.IsLawful) (h : Bool × Bool × Bool)
    (ha : Admitted g h) (B : Finset Lattice) :
    sitesOf g Periods.plane Periods.plane (B.map (coarseSite h).toEmbedding) =
      (sitesOf g Periods.plane Periods.plane B).map (fineSite g h).toEmbedding := by
  ext x
  simp only [sitesOf, Finset.mem_biUnion, Finset.mem_image, Finset.mem_map]
  constructor
  · rintro ⟨Y,⟨Y,hY,rfl⟩,k,hk,rfl⟩
    obtain ⟨k,rfl⟩ := (fineSite g h).surjective k
    exact ⟨_, ⟨Y,hY,k,(block_mem_sym hg h ha k).1 hk,rfl⟩, siteOf_sym g h ha Y k |>.symm⟩
  · rintro ⟨x,⟨Y,hY,k,hk,rfl⟩,rfl⟩
    exact ⟨symMap h Y,⟨Y,hY,rfl⟩,g.symSite h k,(block_mem_sym hg h ha k).2 hk,
      siteOf_sym g h ha Y k⟩

theorem bondsIn_map {v : Lattice ≃ Lattice} {b : EdgeOf Lattice ≃ EdgeOf Lattice}
    (he : ∀ e, ((b e).1 = v e.1 ∧ Periods.plane.tip (b e) = v (Periods.plane.tip e)) ∨
      ((b e).1 = v (Periods.plane.tip e) ∧ Periods.plane.tip (b e) = v e.1))
    (P : Finset Lattice) :
    Periods.plane.bondsIn (P.map v.toEmbedding) =
      (Periods.plane.bondsIn P).map b.toEmbedding := by
  ext e
  obtain ⟨e,rfl⟩ := b.surjective e
  simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply, Periods.bondsIn, Finset.mem_filter,
    Finset.mem_product, Finset.mem_univ, and_true]
  rcases he e with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · simp [ha,hb]
  · simp [ha,hb,and_comm]

theorem pattern_sym (g : StepGrid) (h : Bool × Bool × Bool)
    (C : Finset (StepLabel Lattice Lattice)) :
    StepOn.patternOf (C.image (symLabel g h)) =
      (StepOn.patternOf C).map (markEquiv g h).toEmbedding := by
  have hm (l : StepLabel Lattice Lattice) :
      (symLabel g h l).marks = l.marks.map (markEquiv g h).toEmbedding := by
    cases l <;> simp [StepLabel.marks, symLabel, StepLabel.map, markEquiv] <;> rfl
  ext k
  simp only [StepOn.patternOf, Finset.mem_biUnion, Finset.mem_image, Finset.mem_map]
  constructor
  · rintro ⟨l,⟨j,hj,rfl⟩,hk⟩
    rw [hm] at hk
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hk
    exact ⟨a,⟨j,hj,ha⟩,rfl⟩
  · rintro ⟨a,⟨j,hj,ha⟩,rfl⟩
    exact ⟨symLabel g h j,⟨j,hj,rfl⟩, by
      rw [hm]
      exact Finset.mem_map.mpr ⟨a,ha,rfl⟩⟩
  
def plaquetteShift (h : Bool × Bool × Bool) : Lattice :=
  ![if h.2.1 then -1 else 0, if h.2.2 then -1 else 0]

def plaquetteEquiv (h : Bool × Bool × Bool) : Lattice ≃ Lattice :=
  (coarseSite h).trans (Equiv.addRight (plaquetteShift h))

theorem plaquettePlace_sym (g : StepGrid) (h : Bool × Bool × Bool) (ha : Admitted g h)
    (Y : Lattice) : g.plaquettePlace (plaquetteEquiv h Y) = placeMap g h (g.plaquettePlace Y) := by
  have hcoord : (fun ν => 2 * (plaquetteEquiv h Y) ν + 1) =
      symMap h (fun ν => 2 * Y ν + 1) := by
    obtain ⟨a,b,c⟩ := h
    ext i
    fin_cases i <;> cases a <;> cases b <;> cases c <;>
      simp [plaquetteEquiv, coarseSite, plaquetteShift, sym_coord] <;> ring
  unfold StepGrid.plaquettePlace
  rw [hcoord]
  change g.twiceCentre + g.mat *ᵥ symMap h (fun ν => 2 * Y ν + 1) =
    symMap h (g.twiceCentre + g.mat *ᵥ (fun ν => 2 * Y ν + 1)) + 2 • centreShift g h
  rw [mat_sym g h ha, sym_add, twice_centre_shift]
  abel

noncomputable def corners (Y : Lattice) : Finset Lattice :=
  {Y, Y + unitStep 0, Y + unitStep 1, Y + unitStep 0 + unitStep 1}

private theorem offsets_diagonal (b c : Bool) :
    let h := (false,b,c)
    ({plaquetteShift h, plaquetteShift h + unitStep 0, plaquetteShift h + unitStep 1,
      plaquetteShift h + (unitStep 0 + unitStep 1)} : Finset Lattice) =
    {0, symMap h (unitStep 0), symMap h (unitStep 1),
      symMap h (unitStep 0) + symMap h (unitStep 1)} := by
  let : DecidableEq Lattice := Fintype.decidablePiFintype
  have hc :
      let h := (false,b,c)
      ({plaquetteShift h, plaquetteShift h + unitStep 0, plaquetteShift h + unitStep 1,
        plaquetteShift h + (unitStep 0 + unitStep 1)} : Finset Lattice) =
      {0, symMap h (unitStep 0), symMap h (unitStep 1),
        symMap h (unitStep 0) + symMap h (unitStep 1)} := by
    cases b <;> cases c <;> decide
  dsimp only at hc ⊢
  convert hc using 1 <;> congr <;> exact Subsingleton.elim _ _

private theorem offsets_exchange (b c : Bool) :
    let h := (true,b,c)
    ({plaquetteShift h, plaquetteShift h + unitStep 0, plaquetteShift h + unitStep 1,
      plaquetteShift h + (unitStep 0 + unitStep 1)} : Finset Lattice) =
    {0, symMap h (unitStep 0), symMap h (unitStep 1),
      symMap h (unitStep 0) + symMap h (unitStep 1)} := by
  let : DecidableEq Lattice := Fintype.decidablePiFintype
  have hc :
      let h := (true,b,c)
      ({plaquetteShift h, plaquetteShift h + unitStep 0, plaquetteShift h + unitStep 1,
        plaquetteShift h + (unitStep 0 + unitStep 1)} : Finset Lattice) =
      {0, symMap h (unitStep 0), symMap h (unitStep 1),
        symMap h (unitStep 0) + symMap h (unitStep 1)} := by
    cases b <;> cases c <;> decide
  dsimp only at hc ⊢
  convert hc using 1 <;> congr <;> exact Subsingleton.elim _ _

theorem corners_sym (h : Bool × Bool × Bool) (Y : Lattice) :
    corners (plaquetteEquiv h Y) = (corners Y).map (coarseSite h).toEmbedding := by
  have hc (z : Lattice) :
      plaquetteEquiv h Y + z = symMap h Y + (plaquetteShift h + z) := by
    change symMap h Y + plaquetteShift h + z = _
    abel
  unfold corners
  simp only [Finset.map_insert, Finset.map_singleton, Equiv.toEmbedding_apply]
  change {plaquetteEquiv h Y, plaquetteEquiv h Y + unitStep 0, plaquetteEquiv h Y + unitStep 1,
    plaquetteEquiv h Y + unitStep 0 + unitStep 1} =
    {symMap h Y, symMap h (Y + unitStep 0), symMap h (Y + unitStep 1),
      symMap h (Y + unitStep 0 + unitStep 1)}
  rw [add_assoc (plaquetteEquiv h Y), hc, hc, hc, sym_add, sym_add,
    sym_add h (Y + unitStep 0), sym_add h Y, add_assoc (symMap h Y)]
  have hp : plaquetteEquiv h Y = symMap h Y + plaquetteShift h := rfl
  rw [hp]
  have hoff :
      ({plaquetteShift h, plaquetteShift h + unitStep 0, plaquetteShift h + unitStep 1,
        plaquetteShift h + (unitStep 0 + unitStep 1)} : Finset Lattice) =
      {0, symMap h (unitStep 0), symMap h (unitStep 1),
        symMap h (unitStep 0) + symMap h (unitStep 1)} := by
    obtain ⟨a,b,c⟩ := h
    cases a
    · exact offsets_diagonal b c
    · exact offsets_exchange b c
  have ht := congrArg (fun P : Finset Lattice => P.image (symMap h Y + ·)) hoff
  simpa only [Finset.image_insert, Finset.image_singleton, add_zero] using ht

theorem plaquettesIn_sym (h : Bool × Bool × Bool) (B : Finset Lattice) :
    Periods.plane.plaquettesIn (B.map (coarseSite h).toEmbedding) =
      (Periods.plane.plaquettesIn B).map (plaquetteEquiv h).toEmbedding := by
  have hm (Y : Lattice) (P : Finset Lattice) :
      Y ∈ Periods.plane.plaquettesIn P ↔ corners Y ⊆ P := by
    rw [Periods.plaquettesIn, Finset.mem_filter]
    simp [corners, Finset.insert_subset_iff, Finset.singleton_subset_iff,
      Periods.plane, Periods.step]
  ext Y
  obtain ⟨Y,rfl⟩ := (plaquetteEquiv h).surjective Y
  rw [Finset.mem_map_equiv, Equiv.symm_apply_apply, hm, hm, corners_sym]
  exact Finset.map_subset_map

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (X : StepOn 𝕜 n Lattice Lattice)
  (h : Bool × Bool × Bool)

def regionMap (B : Finset Lattice) : Finset Lattice := B.map (coarseSite h).toEmbedding

def marksMap (m : Finset (Mark Lattice Lattice)) :=
  m.map (markEquiv X.g h).toEmbedding

theorem site_mem (hg : X.g.IsLawful) (ha : Admitted X.g h)
    (hT : X.T = Periods.plane) (hT' : X.T' = Periods.plane) (B : Finset Lattice) (x : Lattice) :
    X.g.symSite h x ∈ X.sites (regionMap h B) ↔ x ∈ X.sites B := by
  unfold StepOn.sites regionMap
  rw [hT,hT',sitesOf_sym hg h ha]
  exact Finset.mem_map_equiv.trans (by rw [← fineSite_apply, Equiv.symm_apply_apply])

theorem free_sym (hg : X.g.IsLawful) (ha : Admitted X.g h)
    (hT : X.T = Periods.plane) (hT' : X.T' = Periods.plane)
    (B : Finset Lattice) (m : Finset (Mark Lattice Lattice)) :
    X.free (regionMap h B) (marksMap X h m) = (X.free B m).map (fineSite X.g h).toEmbedding := by
  classical
  ext x
  obtain ⟨x,rfl⟩ := (fineSite X.g h).surjective x
  rw [Finset.mem_map_equiv, Equiv.symm_apply_apply]
  simp only [StepOn.free, Finset.mem_filter, fineSite_apply, site_mem X h hg ha hT hT']
  unfold StepOn.Near marksMap
  rw [hT,hT',sitePlace_sym, near_sym X.g h ha]

theorem fixed_sym (hg : X.g.IsLawful) (ha : Admitted X.g h)
    (hT : X.T = Periods.plane) (hT' : X.T' = Periods.plane)
    (B : Finset Lattice) (m : Finset (Mark Lattice Lattice)) :
    X.fixed (regionMap h B) (marksMap X h m) = (X.fixed B m).map (fineSite X.g h).toEmbedding := by
  classical
  ext x
  obtain ⟨x,rfl⟩ := (fineSite X.g h).surjective x
  rw [Finset.mem_map_equiv, Equiv.symm_apply_apply]
  simp only [StepOn.fixed, Finset.mem_filter, fineSite_apply, site_mem X h hg ha hT hT']
  unfold StepOn.Near marksMap
  rw [hT,hT',sitePlace_sym, near_sym X.g h ha]

theorem edges_sym (hg : X.g.IsLawful) (ha : Admitted X.g h)
    (hT : X.T = Periods.plane) (hT' : X.T' = Periods.plane) (B : Finset Lattice) :
    X.edges (regionMap h B) = (X.edges B).map (fineBond X.g h).toEmbedding := by
  unfold StepOn.edges StepOn.sites regionMap
  rw [hT,hT',sitesOf_sym hg h ha]
  apply bondsIn_map
  exact fine_endpoints X.g h

end SigmaModel.ExpSquareSymmetry
