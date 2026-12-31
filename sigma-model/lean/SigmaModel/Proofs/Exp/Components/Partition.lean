module

public import SigmaModel.Proofs.Bg.Polymer.Gas.ConnectedSelections

/-! Finite overlap partitions for the component product (L1485, L1503–L1505). -/

public section

namespace SigmaModel.Bg.Polymer.Gas

open Classical

variable {P B : Type*} {supp : P → Finset B} {D : Finset P}

private theorem component_reachable {x y : P} :
    y ∈ component supp D x ↔
      ∃ (hx : x ∈ D) (hy : y ∈ D),
        ((overlapGraph supp).induce (D : Set P)).Reachable ⟨x,hx⟩ ⟨y,hy⟩ := by
  simp only [component, Finset.mem_filter]
  exact ⟨And.right, fun ⟨hx, hy, h⟩ => ⟨hy, hx, hy, h⟩⟩

private theorem component_eq_of_common {x y z : P}
    (hx : z ∈ component supp D x) (hy : z ∈ component supp D y) :
    component supp D x = component supp D y := by
  obtain ⟨hxD,hz,hxz⟩ := component_reachable.mp hx
  obtain ⟨hyD,_,hyz⟩ := component_reachable.mp hy
  ext w
  simp only [component_reachable]
  exact ⟨fun ⟨_,hw,hxw⟩ => ⟨hyD,hw,hyz.trans (hxz.symm.trans hxw)⟩,
    fun ⟨_,hw,hyw⟩ => ⟨hxD,hw,hxz.trans (hyz.symm.trans hyw)⟩⟩

/-- Distinct overlap components have disjoint spatial supports. -/
theorem component_supports_disjoint :
    pairwiseDisjoint (supportUnion supp) (components supp D) := by
  intro C hC C' hC' hne
  obtain ⟨x,_,rfl⟩ := mem_components.mp hC
  obtain ⟨y,_,rfl⟩ := mem_components.mp hC'
  by_contra hd
  obtain ⟨b,hb,hb'⟩ := Finset.not_disjoint_iff.mp hd
  obtain ⟨p,hp,hbp⟩ := Finset.mem_biUnion.mp hb
  obtain ⟨q,hq,hbq⟩ := Finset.mem_biUnion.mp hb'
  have hq' := component_closed hp (component_subset y hq)
    (Finset.not_disjoint_iff.mpr ⟨b,hbp,hbq⟩)
  exact hne (component_eq_of_common hq' hq)

private theorem component_mono {E : Finset P} (hED : E ⊆ D) (x : P) :
    component supp E x ⊆ component supp D x := by
  intro y hy
  obtain ⟨hx,hy,h⟩ := component_reachable.mp hy
  let f : (overlapGraph supp).induce (E : Set P) →g
      (overlapGraph supp).induce (D : Set P) :=
    ⟨fun a => ⟨a.val,hED a.property⟩, fun adj => adj⟩
  exact component_reachable.mpr ⟨hED hx,hED hy,h.map f⟩

private theorem component_of_subset {E : Finset P} (hED : E ⊆ D) {x : P}
    (hx : x ∈ E) (hC : component supp D x ⊆ E) :
    component supp E x = component supp D x := by
  apply Finset.Subset.antisymm (component_mono hED x)
  intro y hy
  obtain ⟨hxD,hyD,hr⟩ := component_reachable.mp hy
  have hstay (z : D) (hz : ((overlapGraph supp).induce (D : Set P)).Reachable
      ⟨x,hxD⟩ z) : z.val ∈ E :=
    hC (component_reachable.mpr ⟨hxD,z.property,hz⟩)
  have hr' : ∃ hz : y ∈ E,
      ((overlapGraph supp).induce (E : Set P)).Reachable ⟨x,hx⟩ ⟨y,hz⟩ := by
    have aux (z : D) (hz : ((overlapGraph supp).induce (D : Set P)).Reachable
        ⟨x,hxD⟩ z) :
        ∃ hz' : z.val ∈ E, ((overlapGraph supp).induce (E : Set P)).Reachable
          ⟨x,hx⟩ ⟨z.val,hz'⟩ := by
      rw [SimpleGraph.reachable_iff_reflTransGen] at hz
      induction hz with
      | refl => exact ⟨hx,SimpleGraph.Reachable.refl _⟩
      | @tail a b hab hstep ih =>
        obtain ⟨ha,haR⟩ := ih
        have hreach : ((overlapGraph supp).induce (D : Set P)).Reachable ⟨x,hxD⟩ b := by
          rw [SimpleGraph.reachable_iff_reflTransGen]
          exact Relation.ReflTransGen.tail hab hstep
        have hb := hstay b hreach
        have hab' : ((overlapGraph supp).induce (E : Set P)).Adj ⟨a.val,ha⟩ ⟨b.val,hb⟩ :=
          SimpleGraph.induce_adj.mpr (SimpleGraph.induce_adj.mp hstep)
        exact ⟨hb,haR.trans hab'.reachable⟩
    exact aux ⟨y,hyD⟩ hr
  obtain ⟨hyE,hrE⟩ := hr'
  exact component_reachable.mpr ⟨hx,hyE,hrE⟩

/-- The components of a union of selected components are exactly those selected components. -/
theorem components_subfamily {F : Finset (Finset P)} (hF : F ⊆ components supp D) :
    components supp (F.biUnion id) = F := by
  have hED : F.biUnion id ⊆ D := by
    intro x hx
    obtain ⟨C,hC,hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨a,_,rfl⟩ := mem_components.mp (hF hC)
    exact component_subset a hx
  have heq {C : Finset P} (hC : C ∈ F) {x : P} (hx : x ∈ C) :
      component supp (F.biUnion id) x = C := by
    obtain ⟨a,ha,rfl⟩ := mem_components.mp (hF hC)
    have hxD := component_subset a hx
    have he := component_eq_of_common (self_mem_component (supp := supp) hxD) hx
    rw [component_of_subset hED (Finset.mem_biUnion.mpr ⟨_,hC,hx⟩)
      (he ▸ Finset.subset_biUnion_of_mem id hC),he]
  ext C
  rw [mem_components]
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨C,hC,hxC⟩ := Finset.mem_biUnion.mp hx
    rwa [heq hC hxC]
  · intro hC
    obtain ⟨a,ha,haC⟩ := mem_components.mp (hF hC)
    have hx : a ∈ C := haC ▸ self_mem_component ha
    exact ⟨a,Finset.mem_biUnion.mpr ⟨C,hC,hx⟩,heq hC hx⟩

end SigmaModel.Bg.Polymer.Gas
