module

public import SigmaModel.Proofs.Exp.Region.Polynomial
public import SigmaModel.Proofs.Loc.Near.PolygonGeometry
public import SigmaModel.Proofs.Step.LowExpansion.DisplacementTail
public import SigmaModel.Proofs.Tools.TorusDist.Distance

/-! Plane polynomial readout and support (L2040, L2057–L2060). The path endpoint
proof adapts this repository's SigmaModel/Proofs/Exp/Region/Polynomial.lean. -/

public section

namespace SigmaModel.LowExpansionAux

open Classical LocSiteSums

theorem path_endpoint (o d : Site 0 0) :
    o + d = o ∨ ∃ e ∈ pathBonds o d, o + d = e.1 ∨ o + d = e.tip := by
  classical
  obtain ⟨a,b⟩ := d
  change ℤ at a b
  by_cases ha : a = 0
  · subst a
    by_cases hb : b = 0
    · subst b
      left
      change o + (0 : Site 0 0) = o
      simp
    · right
      by_cases hb' : 0 < b
      · refine ⟨(o + ((0,((b-1 : ℤ) : ZMod 0)) : Site 0 0),1),?_,Or.inr ?_⟩
        · apply Finset.mem_union_right
          apply Finset.mem_image.mpr
          refine ⟨(0,b-1),?_,?_⟩
          · simp only [Finset.mem_product,Finset.mem_insert,Finset.mem_singleton,
              Finset.mem_Ico,coordInt]
            simp [min_eq_left hb'.le,max_eq_right hb'.le]
            omega
          · rfl
        · unfold Bond.tip
          change o + ((0,b) : Site 0 0) =
            o + ((0,((b-1 : ℤ) : ZMod 0)) : Site 0 0) + ((0,1) : Site 0 0)
          rw [add_assoc]
          congr 1
          apply Prod.ext
          · change (0 : ℤ) = 0 + 0
            omega
          · change b = b - 1 + 1
            omega
      · refine ⟨(o + ((0,b) : Site 0 0),1),?_,Or.inl rfl⟩
        apply Finset.mem_union_right
        apply Finset.mem_image.mpr
        refine ⟨(0,b),?_,rfl⟩
        simp only [Finset.mem_product,Finset.mem_insert,Finset.mem_singleton,
          Finset.mem_Ico,coordInt]
        simp [min_eq_right (show b ≤ 0 by omega),max_eq_left (show b ≤ 0 by omega)]
        omega
  · right
    by_cases ha' : 0 < a
    · refine ⟨(o + ((((a-1 : ℤ) : ZMod 0),b) : Site 0 0),0),?_,Or.inr ?_⟩
      · apply Finset.mem_union_left
        apply Finset.mem_image.mpr
        refine ⟨(a-1,b),?_,rfl⟩
        simp only [Finset.mem_product,Finset.mem_insert,Finset.mem_singleton,
          Finset.mem_Ico,coordInt]
        simp [min_eq_left ha'.le,max_eq_right ha'.le]
        omega
      · unfold Bond.tip
        change o + ((a,b) : Site 0 0) =
          o + ((((a-1 : ℤ) : ZMod 0),b) : Site 0 0) + ((1,0) : Site 0 0)
        rw [add_assoc]
        congr 1
        apply Prod.ext
        · change a = a - 1 + 1
          omega
        · change b = b + 0
          omega
    · refine ⟨(o + ((a,b) : Site 0 0),0),?_,Or.inl rfl⟩
      apply Finset.mem_union_left
      apply Finset.mem_image.mpr
      refine ⟨(a,b),?_,rfl⟩
      simp only [Finset.mem_product,Finset.mem_insert,Finset.mem_singleton,
        Finset.mem_Ico,coordInt]
      simp [min_eq_right (show a ≤ 0 by omega),max_eq_left (show a ≤ 0 by omega)]
      omega

/-- The compensating square includes the anchor in the graph, even when the family
of old polynomial displacements is empty. -/
theorem poly_anchor_mem {k : ℕ} (r : Fin k → Site 0 0 × Site 0 0)
    (sym : Finset (Bool × Bool × Bool)) (o : Site 0 0) :
    (o,0) ∈ polyGraphOn sym r o := by
  classical
  apply Finset.mem_union_right
  apply Finset.mem_biUnion.mpr
  refine ⟨0,Finset.mem_univ _,?_⟩
  apply Finset.mem_union_left
  apply Finset.mem_union_left
  apply Finset.mem_image.mpr
  refine ⟨(0,0),?_,?_⟩
  · simp only [step,coordInt,Finset.mem_product,Finset.mem_Ico]
    refine ⟨?_,Finset.mem_insert_self _ _⟩
    change min (0:ℤ) 1 ≤ 0 ∧ 0 < max (0:ℤ) 1
    decide
  · change (o + (0 : Site 0 0),0) = (o,0)
    rw [add_zero]

theorem poly_anchor_site {k : ℕ} (r : Fin k → Site 0 0 × Site 0 0)
    (sym : Finset (Bool × Bool × Bool)) (o : Site 0 0) :
    toLattice o ∈ Periods.plane.sites
      ((polyGraphOn sym r o).image fun e => (toLattice e.1,e.2)) := by
  classical
  simp only [Periods.sites,Finset.mem_union,Finset.mem_image]
  exact Or.inl ⟨(toLattice o,0),⟨(o,0),poly_anchor_mem r sym o,rfl⟩,rfl⟩

theorem poly_site_dist {k : ℕ} (r : Fin k → Site 0 0 × Site 0 0)
    (sym : Finset (Bool × Bool × Bool)) (o : Site 0 0) {x : Lattice}
    (hx : x ∈ Periods.plane.sites
      ((polyGraphOn sym r o).image fun e => (toLattice e.1,e.2))) :
    Periods.plane.dist (toLattice o) x ≤ 4 + 4*LocNear.polyLength r := by
  have h := LocNear.poly_diameter r sym o (2*polyRadius r) le_rfl
  exact (Tools.dist_le_graphDist _ _ _).trans
    ((h _ (poly_anchor_site r sym o) _ hx).trans (by linarith [LocNear.poly_radius_length r]))

/-- Agreement on the vertices of the graph implies agreement of its polynomial, including
the compensating square. -/
theorem polyTerm_read_of_sites {k n : ℕ} (r : Fin k → Site 0 0 × Site 0 0)
    (sym : Finset (Bool × Bool × Bool)) (o : Site 0 0) (p q : Config Lattice n)
    (h : ∀ x ∈ Periods.plane.sites
      ((polyGraphOn sym r o).image fun e => (toLattice e.1,e.2)), p x = q x) :
    polyTermOn sym r o (Periods.plane.extend p) =
      polyTermOn sym r o (Periods.plane.extend q) := by
  classical
  have ho : Periods.plane.extend p o = Periods.plane.extend q o :=
    h _ (poly_anchor_site r sym o)
  have hAt (d : Site 0 0) (hd : pathBonds o d ⊆ polyGraphOn sym r o) :
      Periods.plane.extend p (o+d) = Periods.plane.extend q (o+d) := by
    rcases path_endpoint o d with he | ⟨e,he,hed⟩
    · rw [he,ho]
    · rcases hed with heq | heq
      · rw [heq]
        apply h
        simp only [Periods.sites,Finset.mem_union,Finset.mem_image]
        exact Or.inl ⟨(toLattice e.1,e.2),⟨e,hd he,rfl⟩,rfl⟩
      · rw [heq]
        unfold Periods.extend
        rw [LocSiteSums.planeTip_proj]
        apply h
        simp only [Periods.sites,Finset.mem_union,Finset.mem_image]
        exact Or.inr ⟨(toLattice e.1,e.2),⟨e,hd he,rfl⟩,rfl⟩
  have hunit (i : Fin 2) :
      Periods.plane.extend p (o+step 0 0 i) = Periods.plane.extend q (o+step 0 0 i) ∧
      Periods.plane.extend p (o-step 0 0 i) = Periods.plane.extend q (o-step 0 0 i) := by
    constructor
    · apply hAt
      intro e he
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨i,Finset.mem_univ _,Finset.mem_union_left _ he⟩)
    · rw [sub_eq_add_neg]
      apply hAt
      intro e he
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨i,Finset.mem_univ _,Finset.mem_union_right _ he⟩)
  unfold polyTermOn
  congr 1
  · congr 1
    apply Finset.sum_congr rfl
    intro g hg
    apply Finset.prod_congr rfl
    intro i _
    have hp : pathBonds o (sqMap g (r i).1) ∪ pathBonds o (sqMap g (r i).2) ⊆
        polyGraphOn sym r o := fun e he => Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨g,hg,Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,he⟩⟩)
    have h₁ := hAt _ (fun e he => hp (Finset.mem_union_left _ he))
    have h₂ := hAt _ (fun e he => hp (Finset.mem_union_right _ he))
    simp only [tangAt,ho,h₁,h₂]
  · split
    · congr 1
      unfold unitSquare
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      simp only [tangAt,ho,(hunit i).1,(hunit i).2]
    · rfl

end SigmaModel.LowExpansionAux
