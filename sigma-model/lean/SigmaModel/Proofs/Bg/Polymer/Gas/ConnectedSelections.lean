module

public import SigmaModel.Statements.Bg.Polymer.GasResummation

/-!
# Connected selections

Proves `ConnectedSelections.Stmt`, the finite regrouping in L1471–1505 and L1521.
The component argument is adapted from balaban-lean, `Balaban/Polymer/Decomposition.lean`
(Apache-2.0, repository file LICENSE).
-/

public section

open scoped BigOperators Classical

namespace SigmaModel.Bg.Polymer.Gas

variable {P B : Type*} {supp : P → Finset B} {D C : Finset P}

private theorem mem_component {x y : P} :
    y ∈ component supp D x ↔
      ∃ (hx : x ∈ D) (hy : y ∈ D),
        ((overlapGraph supp).induce (D : Set P)).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
  simp only [component, Finset.mem_filter]
  exact ⟨And.right, fun ⟨hx, hy, h⟩ => ⟨hy, hx, hy, h⟩⟩

theorem component_subset (x : P) : component supp D x ⊆ D :=
  Finset.filter_subset _ _

theorem self_mem_component {x : P} (hx : x ∈ D) : x ∈ component supp D x :=
  mem_component.mpr ⟨hx, hx, SimpleGraph.Reachable.refl _⟩

private theorem component_eq_of_mem {x y : P} (hy : y ∈ component supp D x) :
    component supp D y = component supp D x := by
  obtain ⟨hx, hy, hxy⟩ := mem_component.mp hy
  ext z
  simp only [mem_component]
  exact ⟨fun ⟨_, hz, hyz⟩ => ⟨hx, hz, hxy.trans hyz⟩,
    fun ⟨_, hz, hxz⟩ => ⟨hy, hz, hxy.symm.trans hxz⟩⟩

private theorem adj_of_overlap {x y : D} (hne : x.val ≠ y.val)
    (h : ¬ Disjoint (supp x.val) (supp y.val)) :
    ((overlapGraph supp).induce (D : Set P)).Adj x y :=
  SimpleGraph.induce_adj.mpr <|
    (SimpleGraph.fromRel_adj (fun a b => ¬ Disjoint (supp a) (supp b)) _ _).mpr
      ⟨hne, Or.inl h⟩

private theorem overlap_of_adj {x y : D}
    (h : ((overlapGraph supp).induce (D : Set P)).Adj x y) :
    ¬ Disjoint (supp x.val) (supp y.val) := by
  rcases ((SimpleGraph.fromRel_adj _ _ _).mp (SimpleGraph.induce_adj.mp h)).2 with h | h
  · exact h
  · exact fun hd => h hd.symm

private theorem reach_stays
    (closed : ∀ a ∈ C, ∀ b ∈ D, ¬ Disjoint (supp a) (supp b) → b ∈ C)
    {x y : D} (h : ((overlapGraph supp).induce (D : Set P)).Reachable x y)
    (hx : x.val ∈ C) :
    ∃ hy : y.val ∈ C,
      ((overlapGraph supp).induce (C : Set P)).Reachable ⟨x.val, hx⟩ ⟨y.val, hy⟩ := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact ⟨hx, SimpleGraph.Reachable.refl _⟩
  | @tail a b _ hab ih =>
      obtain ⟨ha, hxa⟩ := ih
      have hb := closed a.val ha b.val b.property (overlap_of_adj hab)
      have hab' : ((overlapGraph supp).induce (C : Set P)).Adj
          ⟨a.val, ha⟩ ⟨b.val, hb⟩ :=
        SimpleGraph.induce_adj.mpr (SimpleGraph.induce_adj.mp hab)
      exact ⟨hb, hxa.trans hab'.reachable⟩

theorem component_closed {x a b : P} (ha : a ∈ component supp D x)
    (hb : b ∈ D) (h : ¬ Disjoint (supp a) (supp b)) : b ∈ component supp D x := by
  by_cases hab : a = b
  · exact hab ▸ ha
  · obtain ⟨hx, ha, hxa⟩ := mem_component.mp ha
    have hab' : ((overlapGraph supp).induce (D : Set P)).Adj ⟨a, ha⟩ ⟨b, hb⟩ :=
      adj_of_overlap hab h
    exact mem_component.mpr ⟨hx, hb, hxa.trans hab'.reachable⟩

private theorem connected_component {x : P} (hx : x ∈ D) :
    connected supp (component supp D x) := by
  rw [connected, SimpleGraph.connected_iff]
  refine ⟨fun a b => ?_, ⟨⟨x, self_mem_component hx⟩⟩⟩
  obtain ⟨_, _, hxa⟩ := mem_component.mp a.property
  obtain ⟨_, _, hxb⟩ := mem_component.mp b.property
  exact (reach_stays (fun _ ha _ hb h => component_closed ha hb h)
    (hxa.symm.trans hxb) a.property).choose_spec

theorem mem_components {F : Finset P} :
    F ∈ components supp D ↔ ∃ x ∈ D, component supp D x = F :=
  Finset.mem_image

theorem component_union : (components supp D).biUnion id = D := by
  ext x
  rw [Finset.mem_biUnion]
  exact ⟨fun ⟨_, hC, hx⟩ => by
      obtain ⟨y, _, rfl⟩ := mem_components.mp hC
      exact component_subset y hx,
    fun hx => ⟨component supp D x, mem_components.mpr ⟨x, hx, rfl⟩, self_mem_component hx⟩⟩

private theorem components_disjoint :
    pairwiseDisjoint (supportUnion supp) (components supp D) := by
  intro C hC C' hC' hne
  obtain ⟨x, _, rfl⟩ := mem_components.mp hC
  obtain ⟨y, _, rfl⟩ := mem_components.mp hC'
  by_contra hd
  obtain ⟨b, hb, hb'⟩ := Finset.not_disjoint_iff.mp hd
  obtain ⟨p, hp, hbp⟩ := Finset.mem_biUnion.mp hb
  obtain ⟨q, hq, hbq⟩ := Finset.mem_biUnion.mp hb'
  have hq' := component_closed hp (component_subset y hq)
    (Finset.not_disjoint_iff.mpr ⟨b, hbp, hbq⟩)
  exact hne ((component_eq_of_mem hq').symm.trans (component_eq_of_mem hq))

private theorem reach_mono (hCD : C ⊆ D) {a b : C}
    (h : ((overlapGraph supp).induce (C : Set P)).Reachable a b) :
    ((overlapGraph supp).induce (D : Set P)).Reachable
      ⟨a.val, hCD a.property⟩ ⟨b.val, hCD b.property⟩ := by
  let f : (overlapGraph supp).induce (C : Set P) →g
      (overlapGraph supp).induce (D : Set P) :=
    ⟨fun x => ⟨x.val, hCD x.property⟩, fun adj => adj⟩
  exact h.map f

private theorem component_of_disjoint_family {F : Finset (Finset P)}
    (hd : pairwiseDisjoint (supportUnion supp) F) (hC : C ∈ F)
    (hc : connected supp C) {x : P} (hx : x ∈ C) :
    component supp (F.biUnion id) x = C := by
  have hsub : C ⊆ F.biUnion id := Finset.subset_biUnion_of_mem id hC
  have hclosed : ∀ a ∈ C, ∀ b ∈ F.biUnion id,
      ¬ Disjoint (supp a) (supp b) → b ∈ C := by
    intro a ha b hb hab
    obtain ⟨C', hC', hb⟩ := Finset.mem_biUnion.mp hb
    by_cases he : C = C'
    · exact he.symm ▸ hb
    · exact (hab ((hd C hC C' hC' he).mono
        (Finset.subset_biUnion_of_mem supp ha) (Finset.subset_biUnion_of_mem supp hb))).elim
  ext y
  rw [mem_component]
  exact ⟨fun ⟨_, _, h⟩ => (reach_stays hclosed h hx).choose,
    fun hy => ⟨hsub hx, hsub hy, reach_mono hsub (hc.preconnected ⟨x, hx⟩ ⟨y, hy⟩)⟩⟩

private theorem components_of_disjoint_family {F : Finset (Finset P)}
    (hd : pairwiseDisjoint (supportUnion supp) F) (hc : ∀ C ∈ F, connected supp C) :
    components supp (F.biUnion id) = F := by
  ext C
  rw [mem_components]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨C, hC, hxC⟩ := Finset.mem_biUnion.mp hx
    rwa [component_of_disjoint_family hd hC (hc C hC) hxC]
  · intro hC
    obtain ⟨⟨x, hx⟩⟩ := (hc C hC).nonempty
    exact ⟨x, Finset.mem_biUnion.mpr ⟨C, hC, hx⟩,
      component_of_disjoint_family hd hC (hc C hC) hx⟩

/-- A product over labels factors over their overlap components. -/
theorem prod_components {R : Type*} [CommMonoid R] (f : P → R) :
    (∏ p ∈ D, f p) = ∏ C ∈ components supp D, ∏ p ∈ C, f p := by
  have hd : Set.PairwiseDisjoint (components supp D : Set (Finset P)) id := by
    intro C hC C' hC' hne
    obtain ⟨x, _, rfl⟩ := mem_components.mp hC
    obtain ⟨y, _, rfl⟩ := mem_components.mp hC'
    apply Finset.disjoint_left.mpr
    intro p hp hp'
    exact hne ((component_eq_of_mem hp).symm.trans (component_eq_of_mem hp'))
  simpa only [component_union, id_eq] using Finset.prod_biUnion (f := f) hd

/-- Regroup a finite sum by overlap components, retaining a test on the full selection. -/
theorem sum_by_components {R : Type*} [Fintype P] [CommSemiring R]
    (supp : P → Finset B) (valid good : Finset P → Prop) (w : Finset P → R)
    (hvalid : ∀ D, valid D ↔ ∀ C ∈ components supp D, valid C)
    (hw : ∀ D, valid D → w D = ∏ C ∈ components supp D, w C) :
    (∑ D ∈ (Finset.univ : Finset (Finset P)).filter (fun D => valid D ∧ good D), w D) =
      ∑ F ∈ (Finset.univ : Finset (Finset (Finset P))).filter (fun F =>
        pairwiseDisjoint (supportUnion supp) F ∧
        (∀ C ∈ F, connected supp C ∧ valid C) ∧ good (F.biUnion id)),
        ∏ C ∈ F, w C := by
  refine Finset.sum_nbij' (components supp) (fun F => F.biUnion id) ?_ ?_ ?_ ?_ ?_
  · intro D hD
    have ⟨hv, hg⟩ := (Finset.mem_filter.mp hD).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, components_disjoint, ?_, ?_⟩
    · intro C hC
      obtain ⟨x, hx, rfl⟩ := mem_components.mp hC
      exact ⟨connected_component hx, (hvalid D).mp hv _ hC⟩
    · simpa only [component_union] using hg
  · intro F hF
    obtain ⟨hd, hc, hg⟩ := (Finset.mem_filter.mp hF).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hvalid _).mpr ?_, hg⟩
    rw [components_of_disjoint_family hd (fun C hC => (hc C hC).1)]
    exact fun C hC => (hc C hC).2
  · exact fun _ _ => component_union
  · intro F hF
    obtain ⟨hd, hc, _⟩ := (Finset.mem_filter.mp hF).2
    exact components_of_disjoint_family hd (fun C hC => (hc C hC).1)
  · exact fun D hD => hw D (Finset.mem_filter.mp hD).2.1

end SigmaModel.Bg.Polymer.Gas

namespace SigmaModel

theorem Bg.ConnectedSelections.proof : Bg.ConnectedSelections.Stmt := by
  intro P B R _ _ supp valid good w _ hvalid hw
  exact Bg.Polymer.Gas.sum_by_components supp valid good w hvalid hw

end SigmaModel
