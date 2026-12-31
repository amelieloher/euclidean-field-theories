module

public import SigmaModel.Statements.Loc.ChordScore
public import SigmaModel.Proofs.Obs.Loads.Distance
import SigmaModel.Proofs.Loc.SiteSums.PlaneGeometry

/-!
The support of retained polynomials for `LocChordScore`, L3065.
The plane endpoint lemmas follow `SigmaModel/Proofs/Obs/Classes/PolyTerms.lean` in this project.
-/

public section

namespace SigmaModel.LocScore

variable {h : ℕ}

private theorem base_mem_sites {X : Finset (Bond 0)} {e : Bond 0} (he : e ∈ X) :
    e.1 ∈ bondSites X :=
  Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst he)

private theorem tip_mem_sites {X : Finset (Bond 0)} {e : Bond 0} (he : e ∈ X) :
    e.tip ∈ bondSites X :=
  Finset.mem_union_right _ (Finset.mem_image_of_mem Bond.tip he)

private theorem path_end_mem {o r : Site 0 0} (hr : r ≠ 0) :
    o + r ∈ bondSites (pathBonds o r) := by
  obtain ⟨a, b⟩ := r
  rcases lt_trichotomy (coordInt a) 0 with ha | ha | ha
  · refine base_mem_sites (e := (o + (a, b), 0)) (Finset.mem_union_left _ ?_)
    exact Finset.mem_image.mpr ⟨(coordInt a, coordInt b), Finset.mem_product.mpr
      ⟨Finset.mem_Ico.mpr ⟨min_le_right _ _, ha.trans_le (le_max_left _ _)⟩, by simp⟩, rfl⟩
  · have ha' : a = 0 := ha
    subst a
    have hb : coordInt b ≠ 0 := by
      intro hb
      exact hr (Prod.ext rfl hb)
    rcases lt_or_gt_of_ne hb with hb | hb
    · refine base_mem_sites (e := (o + (0, b), 1)) (Finset.mem_union_right _ ?_)
      exact Finset.mem_image.mpr ⟨(0, coordInt b), Finset.mem_product.mpr
        ⟨by simp, Finset.mem_Ico.mpr ⟨min_le_right _ _, hb.trans_le (le_max_left _ _)⟩⟩, rfl⟩
    · let b' : ZMod 0 := (coordInt b - 1 : ℤ)
      have he : (o + (0, b'), 1) ∈ pathBonds o (0, b) := by
        refine Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨(0, coordInt b - 1), ?_, rfl⟩)
        refine Finset.mem_product.mpr ⟨by simp, Finset.mem_Ico.mpr ?_⟩
        change min 0 (coordInt b) ≤ coordInt b - 1 ∧ coordInt b - 1 < max 0 (coordInt b)
        omega
      have hs : b' + 1 = b := by
        change coordInt b - 1 + 1 = coordInt b
        omega
      simpa [Bond.tip, step, add_assoc, Prod.mk_add_mk, hs] using tip_mem_sites he
  · let a' : ZMod 0 := (coordInt a - 1 : ℤ)
    have he : (o + (a', b), 0) ∈ pathBonds o (a, b) := by
      refine Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨(coordInt a - 1, coordInt b), ?_, rfl⟩)
      refine Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ?_, by simp⟩
      change min 0 (coordInt a) ≤ coordInt a - 1 ∧ coordInt a - 1 < max 0 (coordInt a)
      omega
    have hs : a' + 1 = a := by
      change coordInt a - 1 + 1 = coordInt a
      omega
    simpa [Bond.tip, step, add_assoc, Prod.mk_add_mk, hs] using tip_mem_sites he

private theorem sites_mono {X Y : Finset (Bond 0)} (hXY : X ⊆ Y) :
    bondSites X ⊆ bondSites Y :=
  Finset.union_subset_union (Finset.image_subset_image hXY) (Finset.image_subset_image hXY)

private theorem unit_paths_le (sym : Finset (Bool × Bool × Bool))
    (r : Fin h → Site 0 0 × Site 0 0) (o : Site 0 0) (i : Fin 2) :
    pathBonds o (step 0 0 i) ∪ pathBonds o (-step 0 0 i) ⊆ polyGraphOn sym r o := by
  intro e he
  exact Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, he⟩)

theorem polyAnchor_mem (sym : Finset (Bool × Bool × Bool))
    (r : Fin h → Site 0 0 × Site 0 0) (o : Site 0 0) :
    o ∈ bondSites (polyGraphOn sym r o) := by
  apply base_mem_sites (e := (o, 0))
  apply unit_paths_le sym r o 0
  apply Finset.mem_union_left _
  apply Finset.mem_union_left _
  refine Finset.mem_image.mpr ⟨((0, 0) : ℤ × ℤ), ?_, ?_⟩
  · refine Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ?_, by simp⟩
    change min (0 : ℤ) 1 ≤ 0 ∧ 0 < max 0 1
    decide
  · change (o + (0 : Site 0 0), (0 : Fin 2)) = (o, 0)
    rw [add_zero]

private theorem endpoint_mem {X : Finset (Bond 0)} {o d : Site 0 0}
    (ho : o ∈ bondSites X) (hd : pathBonds o d ⊆ X) : o + d ∈ bondSites X := by
  by_cases hz : d = 0
  · simpa [hz] using ho
  · exact sites_mono hd (path_end_mem hz)

theorem polyUnit_mem (sym : Finset (Bool × Bool × Bool))
    (r : Fin h → Site 0 0 × Site 0 0) (o : Site 0 0) (i : Fin 2) :
    o + step 0 0 i ∈ bondSites (polyGraphOn sym r o) ∧
      o - step 0 0 i ∈ bondSites (polyGraphOn sym r o) := by
  refine ⟨endpoint_mem (polyAnchor_mem sym r o)
    (Finset.subset_union_left.trans (unit_paths_le sym r o i)), ?_⟩
  rw [sub_eq_add_neg]
  exact endpoint_mem (polyAnchor_mem sym r o)
    (Finset.subset_union_right.trans (unit_paths_le sym r o i))

theorem polyOffsets_mem (sym : Finset (Bool × Bool × Bool))
    (r : Fin h → Site 0 0 × Site 0 0) (o : Site 0 0) {g : Bool × Bool × Bool}
    (hg : g ∈ sym) (i : Fin h) :
    o + sqMap g (r i).1 ∈ bondSites (polyGraphOn sym r o) ∧
      o + sqMap g (r i).2 ∈ bondSites (polyGraphOn sym r o) := by
  have hpath : pathBonds o (sqMap g (r i).1) ∪ pathBonds o (sqMap g (r i).2) ⊆
      polyGraphOn sym r o := fun e he => Finset.mem_union_left _
    (Finset.mem_biUnion.mpr ⟨g, hg, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, he⟩⟩)
  exact ⟨endpoint_mem (polyAnchor_mem sym r o) (Finset.subset_union_left.trans hpath),
    endpoint_mem (polyAnchor_mem sym r o) (Finset.subset_union_right.trans hpath)⟩

open Classical in
theorem polyGraphSites_map (a : Site 0 0) (P : Finset (Bond 0)) (ha : a ∈ bondSites P) :
    toLattice a ∈ Periods.plane.sites (P.image fun e => (toLattice e.1, e.2)) := by
  have hm (e : Bond 0) (he : e ∈ P) :
      (toLattice e.1, e.2) ∈ P.image (fun e => (toLattice e.1, e.2)) :=
    Finset.mem_image_of_mem _ he
  let : DecidableEq Lattice := Classical.decEq Lattice
  unfold bondSites at ha
  unfold Periods.sites
  rcases Finset.mem_union.mp ha with h | h
  · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_union_left _ (Finset.mem_image.mpr
      ⟨(toLattice e.1, e.2), hm e he, rfl⟩)
  · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h
    refine Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨(toLattice e.1, e.2), hm e he, ?_⟩)
    rw [Periods.tip, Periods.step, Bond.tip, LocSiteSums.toLattice_add,
      LocSiteSums.toLattice_step]
    rfl

theorem projected_graphDist {G : Type} [AddCommGroup G] (T : Periods G) (a c : Lattice) :
    T.graphDist (T.proj a) (T.proj c) ≤ Periods.plane.graphDist a c := by
  obtain ⟨z, hz, hn⟩ := ObsLoads.graphDist_witness Periods.plane a c
  change z = c - a at hz
  rw [← hn]
  exact ObsLoads.graphDist_le T (by rw [hz, map_sub])

end SigmaModel.LocScore
