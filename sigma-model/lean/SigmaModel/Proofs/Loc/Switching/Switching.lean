module

public import SigmaModel.Statements.Loc.CoverAssembly
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! `LocSwitchGlue.Stmt` and `LocSwitching.Stmt` (L2939–L2950).
The partition pairs are reindexed by the component through the marked region and the two
partitions of its complement. -/

public section

open scoped BigOperators

namespace SigmaModel
namespace LocSwitchGlue

open Classical
open Finset (mem_biUnion mem_erase mem_filter mem_inter mem_sdiff mem_union)

noncomputable section

private abbrev Parts (A : Type) := Finset (Finset A)
private abbrev Pair (A : Type) := Parts A × Parts A

variable {A : Type}

section

variable [Fintype A]

private theorem mem_partitions {P : Parts A} {S : Finset A} :
    P ∈ locPartitions S ↔
      (∀ p ∈ P, p.Nonempty) ∧ (P : Set (Finset A)).PairwiseDisjoint id ∧
      P.biUnion id = S := by
  simp only [locPartitions, mem_filter, Finset.mem_univ, true_and]

private theorem subpartition {P Q : Parts A} {S : Finset A}
    (hP : P ∈ locPartitions S) (hQ : Q ⊆ P) : Q ∈ locPartitions (Q.biUnion id) := by
  obtain ⟨hne, hd, _⟩ := mem_partitions.mp hP
  exact mem_partitions.mpr ⟨fun p hp => hne p (hQ hp), fun _ hp _ hq => hd (hQ hp) (hQ hq), rfl⟩

private theorem part_eq_of_common {P : Parts A} {S p q : Finset A} {x : A}
    (hP : P ∈ locPartitions S) (hp : p ∈ P) (hq : q ∈ P) (hxp : x ∈ p) (hxq : x ∈ q) :
    p = q := by
  by_contra h
  exact Finset.disjoint_left.mp ((mem_partitions.mp hP).2.1 hp hq h) hxp hxq

private theorem subpartition_complement {P Q : Parts A} {S : Finset A}
    (hP : P ∈ locPartitions S) (hQ : Q ⊆ P) :
    P \ Q ∈ locPartitions (S \ Q.biUnion id) := by
  have h := mem_partitions.mp (subpartition hP (show P \ Q ⊆ P from Finset.sdiff_subset))
  refine mem_partitions.mpr ⟨h.1, h.2.1, ?_⟩
  have hcover := (mem_partitions.mp hP).2.2
  ext x
  simp only [mem_biUnion, mem_sdiff, id_eq]
  constructor
  · rintro ⟨p, ⟨hp, hpQ⟩, hxp⟩
    refine ⟨hcover ▸ mem_biUnion.mpr ⟨p, hp, hxp⟩, ?_⟩
    rintro ⟨q, hq, hxq⟩
    exact hpQ (part_eq_of_common hP hp (hQ hq) hxp hxq ▸ hq)
  · rintro ⟨hx, hout⟩
    obtain ⟨p, hp, hxp⟩ := mem_biUnion.mp (hcover.symm ▸ hx)
    exact ⟨p, ⟨hp, fun hpQ => hout ⟨p, hpQ, hxp⟩⟩, hxp⟩

private theorem disjoint_partition_parts {P Q : Parts A} {S T : Finset A}
    (hP : P ∈ locPartitions S) (hQ : Q ∈ locPartitions T) (hd : Disjoint S T) :
    ∀ p ∈ P, ∀ q ∈ Q, Disjoint p q := by
  intro p hp q hq
  refine Finset.disjoint_left.mpr fun x hxp hxq => ?_
  apply Finset.disjoint_left.mp hd
  · exact (mem_partitions.mp hP).2.2 ▸ mem_biUnion.mpr ⟨p, hp, hxp⟩
  · exact (mem_partitions.mp hQ).2.2 ▸ mem_biUnion.mpr ⟨q, hq, hxq⟩

private theorem disjoint_partitions {P Q : Parts A} {S T : Finset A}
    (hP : P ∈ locPartitions S) (hQ : Q ∈ locPartitions T) (hd : Disjoint S T) :
    Disjoint P Q := by
  refine Finset.disjoint_left.mpr fun p hp hq => ?_
  obtain ⟨x, hx⟩ := (mem_partitions.mp hP).1 p hp
  exact Finset.disjoint_left.mp (disjoint_partition_parts hP hQ hd p hp p hq) hx hx

private theorem union_partition {P Q : Parts A} {S T : Finset A}
    (hP : P ∈ locPartitions S) (hQ : Q ∈ locPartitions T) (hd : Disjoint S T) :
    P ∪ Q ∈ locPartitions (S ∪ T) := by
  obtain ⟨hneP, hdP, hcoverP⟩ := mem_partitions.mp hP
  obtain ⟨hneQ, hdQ, hcoverQ⟩ := mem_partitions.mp hQ
  refine mem_partitions.mpr ⟨?_, ?_, ?_⟩
  · intro p hp
    exact (mem_union.mp hp).elim (hneP p) (hneQ p)
  · rw [Finset.coe_union, Set.pairwiseDisjoint_union]
    exact ⟨hdP, hdQ, fun p hp q hq _ => disjoint_partition_parts hP hQ hd p hp q hq⟩
  · rw [Finset.union_biUnion, hcoverP, hcoverQ]

end

-- The Boolean tag distinguishes parts with the same support in the two copies.
private abbrev Vertex (A : Type) := Bool × Finset A

private def vertices (P : Pair A) : Finset (Vertex A) :=
  (P.1.image fun p => (true, p)) ∪ (P.2.image fun p => (false, p))

private theorem mem_vertices_true {P : Pair A} {p : Finset A} :
    (true, p) ∈ vertices P ↔ p ∈ P.1 := by
  simp [vertices]

private theorem mem_vertices_false {P : Pair A} {p : Finset A} :
    (false, p) ∈ vertices P ↔ p ∈ P.2 := by
  simp [vertices]

private abbrev Step (P : Pair A) (p q : Vertex A) : Prop :=
  p ∈ vertices P ∧ q ∈ vertices P ∧ p.1 ≠ q.1 ∧ (p.2 ∩ q.2).Nonempty

private abbrev Reach (P : Pair A) := Relation.ReflTransGen (Step P)

private theorem reach_symm {P : Pair A} {p q : Vertex A} (h : Reach P p q) : Reach P q p := by
  induction h with
  | refl => exact .refl
  | tail _ hpq ih =>
    refine .head ⟨hpq.2.1, hpq.1, hpq.2.2.1.symm, ?_⟩ ih
    rw [Finset.inter_comm]
    exact hpq.2.2.2

private def component (P : Pair A) (r : Vertex A) : Pair A :=
  (P.1.filter fun p => Reach P r (true, p), P.2.filter fun p => Reach P r (false, p))

private theorem mem_component {P : Pair A} {r p : Vertex A} :
    p ∈ vertices (component P r) ↔ p ∈ vertices P ∧ Reach P r p := by
  obtain ⟨b, p⟩ := p
  cases b
  · simp only [mem_vertices_false, component, mem_filter]
  · simp only [mem_vertices_true, component, mem_filter]

private theorem restrict_reach {P Q : Pair A} {r p : Vertex A}
    (hr : r ∈ vertices Q)
    (hclosed : ∀ ⦃v w⦄, v ∈ vertices Q → Step P v w → w ∈ vertices Q)
    (h : Reach P r p) : p ∈ vertices Q ∧ Reach Q r p := by
  induction h with
  | refl => exact ⟨hr, .refl⟩
  | tail _ hvw ih =>
    have hw := hclosed ih.1 hvw
    exact ⟨hw, ih.2.tail ⟨ih.1, hw, hvw.2.2⟩⟩

private theorem component_closed {P : Pair A} {r p q : Vertex A}
    (hp : p ∈ vertices (component P r)) (h : Step P p q) :
    q ∈ vertices (component P r) :=
  mem_component.mpr ⟨h.2.1, (mem_component.mp hp).2.tail h⟩

private theorem component_connected {P : Pair A} {r : Vertex A} (hr : r ∈ vertices P)
    {p q : Vertex A} (hp : p ∈ vertices (component P r)) (hq : q ∈ vertices (component P r)) :
    Reach (component P r) p q := by
  have hr' : r ∈ vertices (component P r) := mem_component.mpr ⟨hr, .refl⟩
  have path (v : Vertex A) (hv : v ∈ vertices (component P r)) : Reach (component P r) r v :=
    (restrict_reach hr' (fun _ _ => component_closed) (mem_component.mp hv).2).2
  exact (reach_symm (path p hp)).trans (path q hq)

variable [Fintype A]

private def partitionPairs (S T : Finset A) : Finset (Pair A) :=
  (locPartitions S).product (locPartitions T)

private theorem exists_part {S : Finset A} {P : Parts A} (hP : P ∈ locPartitions S)
    {x : A} (hx : x ∈ S) : ∃ p ∈ P, x ∈ p := by
  rw [← (mem_partitions.mp hP).2.2] at hx
  exact mem_biUnion.mp hx

private theorem mem_of_part {S : Finset A} {P : Parts A} {p : Finset A}
    (hP : P ∈ locPartitions S) (hp : p ∈ P) {x : A} (hx : x ∈ p) : x ∈ S :=
  (mem_partitions.mp hP).2.2 ▸ mem_biUnion.mpr ⟨p, hp, hx⟩

private theorem mem_switch_components {P : Pair A} {S : Finset A} {a : A} :
    P ∈ locSwitchComponents S a ↔
      a ∈ P.1.biUnion id ∧ P.1.biUnion id ⊆ S ∧
      P.1 ∈ locPartitions (P.1.biUnion id) ∧ P.2 ∈ locPartitions ((P.1.biUnion id).erase a) ∧
      ∀ p ∈ vertices P, ∀ q ∈ vertices P, Reach P p q := by
  simp only [locSwitchComponents, mem_filter, Finset.mem_univ, true_and]
  rfl

omit [Fintype A] in
private theorem erase_sdiff_erase {S U : Finset A} {a : A} (ha : a ∈ U) :
    S.erase a \ U.erase a = S \ U := by
  ext x
  by_cases hx : x = a <;> simp [hx, ha]

-- The part of the opposite copy containing a shared region is in the same component.
private theorem component_support {P : Pair A} {S : Finset A} {a : A}
    (hP : P ∈ partitionPairs S (S.erase a)) (r : Vertex A) :
    (component P r).2.biUnion id = ((component P r).1.biUnion id).erase a := by
  obtain ⟨h₁, h₀⟩ := Finset.mem_product.mp hP
  ext x
  constructor
  · intro hx
    obtain ⟨q, hq, hxq⟩ := mem_biUnion.mp hx
    have hv := mem_vertices_false.mpr hq
    have hqP := mem_vertices_false.mp (mem_component.mp hv).1
    obtain ⟨hxa, hxS⟩ := mem_erase.mp (mem_of_part h₀ hqP hxq)
    obtain ⟨p, hp, hxp⟩ := exists_part h₁ hxS
    have hstep : Step P (false, q) (true, p) :=
      ⟨mem_vertices_false.mpr hqP, mem_vertices_true.mpr hp, by simp,
        ⟨x, mem_inter.mpr ⟨hxq, hxp⟩⟩⟩
    exact mem_erase.mpr
      ⟨hxa, mem_biUnion.mpr ⟨p, mem_vertices_true.mp (component_closed hv hstep), hxp⟩⟩
  · intro hx
    obtain ⟨hxa, hx⟩ := mem_erase.mp hx
    obtain ⟨p, hp, hxp⟩ := mem_biUnion.mp hx
    have hv := mem_vertices_true.mpr hp
    have hpP := mem_vertices_true.mp (mem_component.mp hv).1
    obtain ⟨q, hq, hxq⟩ := exists_part h₀ (mem_erase.mpr ⟨hxa, mem_of_part h₁ hpP hxp⟩)
    have hstep : Step P (true, p) (false, q) :=
      ⟨mem_vertices_true.mpr hpP, mem_vertices_false.mpr hq, by simp,
        ⟨x, mem_inter.mpr ⟨hxp, hxq⟩⟩⟩
    exact mem_biUnion.mpr ⟨q, mem_vertices_false.mp (component_closed hv hstep), hxq⟩

private theorem component_mem_switch {P : Pair A} {S p : Finset A} {a : A}
    (hP : P ∈ partitionPairs S (S.erase a)) (hp : p ∈ P.1) (ha : a ∈ p) :
    component P (true, p) ∈ locSwitchComponents S a := by
  obtain ⟨h₁, h₀⟩ := Finset.mem_product.mp hP
  have hr := mem_vertices_true.mpr hp
  have hs₁ := subpartition h₁ (show (component P (true, p)).1 ⊆ P.1 from Finset.filter_subset _ _)
  have hs₀ := subpartition h₀ (show (component P (true, p)).2 ⊆ P.2 from Finset.filter_subset _ _)
  refine mem_switch_components.mpr ⟨?_, ?_, hs₁, component_support hP _ ▸ hs₀, ?_⟩
  · exact mem_biUnion.mpr ⟨p, mem_vertices_true.mp (mem_component.mpr ⟨hr, .refl⟩), ha⟩
  · intro x hx
    obtain ⟨q, hq, hxq⟩ := mem_biUnion.mp hx
    exact mem_of_part h₁ (Finset.filter_subset _ _ hq) hxq
  · exact fun _ hq _ ht => component_connected hr hq ht

private def offPartitions (S : Finset A) (Q : Pair A) : Finset (Pair A) :=
  let R := S \ Q.1.biUnion id
  partitionPairs R R

private def join (Q B : Pair A) : Pair A := (Q.1 ∪ B.1, Q.2 ∪ B.2)

private theorem join_partitions {Q B : Pair A} {S : Finset A} {a : A}
    (hQ : Q ∈ locSwitchComponents S a) (hB : B ∈ offPartitions S Q) :
    join Q B ∈ partitionPairs S (S.erase a) := by
  obtain ⟨ha, hsub, h₁, h₀, _⟩ := mem_switch_components.mp hQ
  obtain ⟨hb₁, hb₀⟩ := Finset.mem_product.mp hB
  have hd : Disjoint (Q.1.biUnion id) (S \ Q.1.biUnion id) := Finset.disjoint_sdiff
  have hd' := hd.mono_left (Finset.erase_subset a _)
  have hcover : Q.1.biUnion id ∪ (S \ Q.1.biUnion id) = S :=
    Finset.union_sdiff_of_subset hsub
  apply Finset.mem_product.mpr
  constructor
  · simpa only [join, hcover] using union_partition h₁ hb₁ hd
  · have ha' : a ∉ S \ Q.1.biUnion id := fun hm => (mem_sdiff.mp hm).2 ha
    have hcover' : (Q.1.biUnion id).erase a ∪ (S \ Q.1.biUnion id) = S.erase a := by
      rw [← Finset.erase_eq_of_notMem ha', ← Finset.erase_union_distrib, hcover]
    simpa only [join, hcover'] using union_partition h₀ hb₀ hd'

private theorem join_disjoint {Q B : Pair A} {S : Finset A} {a : A}
    (hQ : Q ∈ locSwitchComponents S a) (hB : B ∈ offPartitions S Q) :
    Disjoint Q.1 B.1 ∧ Disjoint Q.2 B.2 := by
  obtain ⟨_, _, h₁, h₀, _⟩ := mem_switch_components.mp hQ
  obtain ⟨hb₁, hb₀⟩ := Finset.mem_product.mp hB
  have hd : Disjoint (Q.1.biUnion id) (S \ Q.1.biUnion id) := Finset.disjoint_sdiff
  exact ⟨disjoint_partitions h₁ hb₁ hd,
    disjoint_partitions h₀ hb₀ (hd.mono_left (Finset.erase_subset a _))⟩

omit [Fintype A] in
private theorem vertices_subset_join (Q B : Pair A) : vertices Q ⊆ vertices (join Q B) := by
  rintro ⟨b, p⟩ hp
  cases b
  · exact mem_vertices_false.mpr (mem_union.mpr (Or.inl (mem_vertices_false.mp hp)))
  · exact mem_vertices_true.mpr (mem_union.mpr (Or.inl (mem_vertices_true.mp hp)))

-- The complement has disjoint support, so no edge leaves the glued-in component.
private theorem join_closed {Q B : Pair A} {S : Finset A} {a : A}
    (hQ : Q ∈ locSwitchComponents S a) (hB : B ∈ offPartitions S Q)
    {p q : Vertex A} (hp : p ∈ vertices Q) (h : Step (join Q B) p q) : q ∈ vertices Q := by
  obtain ⟨_, _, h₁, h₀, _⟩ := mem_switch_components.mp hQ
  obtain ⟨hb₁, hb₀⟩ := Finset.mem_product.mp hB
  have hd : Disjoint (Q.1.biUnion id) (S \ Q.1.biUnion id) := Finset.disjoint_sdiff
  obtain ⟨b, p⟩ := p
  obtain ⟨c, q⟩ := q
  cases b <;> cases c
  · exact (h.2.2.1 rfl).elim
  · apply mem_vertices_true.mpr
    rcases mem_union.mp (mem_vertices_true.mp h.2.1) with hq | hq
    · exact hq
    · obtain ⟨x, hx⟩ := h.2.2.2
      have hparts := disjoint_partition_parts h₀ hb₁ (hd.mono_left (Finset.erase_subset a _))
        p (mem_vertices_false.mp hp) q hq
      exact (Finset.disjoint_left.mp hparts (mem_inter.mp hx).1 (mem_inter.mp hx).2).elim
  · apply mem_vertices_false.mpr
    rcases mem_union.mp (mem_vertices_false.mp h.2.1) with hq | hq
    · exact hq
    · obtain ⟨x, hx⟩ := h.2.2.2
      have hparts := disjoint_partition_parts h₁ hb₀ hd p (mem_vertices_true.mp hp) q hq
      exact (Finset.disjoint_left.mp hparts (mem_inter.mp hx).1 (mem_inter.mp hx).2).elim
  · exact (h.2.2.1 rfl).elim

private theorem component_join {Q B : Pair A} {S : Finset A} {a : A} {r : Vertex A}
    (hQ : Q ∈ locSwitchComponents S a) (hB : B ∈ offPartitions S Q) (hr : r ∈ vertices Q) :
    component (join Q B) r = Q := by
  have hconn := (mem_switch_components.mp hQ).2.2.2.2
  have hsubset := vertices_subset_join Q B
  have hmem (p : Vertex A) : p ∈ vertices (component (join Q B) r) ↔ p ∈ vertices Q := by
    constructor
    · intro hp
      exact (restrict_reach hr (fun _ _ => join_closed hQ hB) (mem_component.mp hp).2).1
    · intro hp
      refine mem_component.mpr ⟨hsubset hp, ?_⟩
      exact Relation.ReflTransGen.mono
        (fun _ _ h => ⟨hsubset h.1, hsubset h.2.1, h.2.2⟩) _ _ (hconn r hr p hp)
  apply Prod.ext
  · exact Finset.ext fun p => mem_vertices_true.symm.trans ((hmem _).trans mem_vertices_true)
  · exact Finset.ext fun p => mem_vertices_false.symm.trans ((hmem _).trans mem_vertices_false)

private theorem join_injective {Q Q' B B' : Pair A} {S : Finset A} {a : A}
    (hQ : Q ∈ locSwitchComponents S a) (hQ' : Q' ∈ locSwitchComponents S a)
    (hB : B ∈ offPartitions S Q) (hB' : B' ∈ offPartitions S Q')
    (heq : join Q B = join Q' B') : Q = Q' ∧ B = B' := by
  obtain ⟨ha, _, h₁, _⟩ := mem_switch_components.mp hQ
  obtain ⟨ha', _, h₁', _⟩ := mem_switch_components.mp hQ'
  obtain ⟨p, hp, hap⟩ := exists_part h₁ ha
  obtain ⟨q, hq, haq⟩ := exists_part h₁' ha'
  have hfull := (Finset.mem_product.mp (join_partitions hQ hB)).1
  have hpfull : p ∈ (join Q B).1 := mem_union.mpr (Or.inl hp)
  have hqfull : q ∈ (join Q B).1 := heq ▸ mem_union.mpr (Or.inl hq)
  have hpq := part_eq_of_common hfull hpfull hqfull hap haq
  subst q
  have hc := component_join hQ hB (mem_vertices_true.mpr hp)
  rw [heq, component_join hQ' hB' (mem_vertices_true.mpr hq)] at hc
  subst Q'
  refine ⟨rfl, Prod.ext ?_ ?_⟩
  · simpa only [join, Finset.union_sdiff_cancel_left (join_disjoint hQ hB).1,
      Finset.union_sdiff_cancel_left (join_disjoint hQ hB').1]
      using congrArg (fun P : Pair A => P.1 \ Q.1) heq
  · simpa only [join, Finset.union_sdiff_cancel_left (join_disjoint hQ hB).2,
      Finset.union_sdiff_cancel_left (join_disjoint hQ hB').2]
      using congrArg (fun P : Pair A => P.2 \ Q.2) heq

private theorem join_surjective {P : Pair A} {S : Finset A} {a : A}
    (hP : P ∈ partitionPairs S (S.erase a)) (ha : a ∈ S) :
    ∃ Q ∈ locSwitchComponents S a, ∃ B ∈ offPartitions S Q, join Q B = P := by
  obtain ⟨h₁, h₀⟩ := Finset.mem_product.mp hP
  obtain ⟨p, hp, hap⟩ := exists_part h₁ ha
  let Q := component P (true, p)
  have hQ : Q ∈ locSwitchComponents S a := component_mem_switch hP hp hap
  have hsub₁ : Q.1 ⊆ P.1 := Finset.filter_subset _ _
  have hsub₀ : Q.2 ⊆ P.2 := Finset.filter_subset _ _
  have hs : Q.2.biUnion id = (Q.1.biUnion id).erase a := component_support hP _
  have hb₁ := subpartition_complement h₁ hsub₁
  have hb₀ := subpartition_complement h₀ hsub₀
  rw [hs, erase_sdiff_erase (mem_switch_components.mp hQ).1] at hb₀
  exact ⟨Q, hQ, (P.1 \ Q.1, P.2 \ Q.2), Finset.mem_product.mpr ⟨hb₁, hb₀⟩,
    Prod.ext (Finset.union_sdiff_of_subset hsub₁) (Finset.union_sdiff_of_subset hsub₀)⟩

private def pairWeight (C₀ C₁ : Finset A → ℝ) (P : Pair A) : ℝ :=
  (∏ U ∈ P.1, C₁ U) * ∏ U ∈ P.2, C₀ U

private theorem sum_partition_pairs (C₀ C₁ : Finset A → ℝ) (S T : Finset A) :
    (∑ P ∈ partitionPairs S T, pairWeight C₀ C₁ P) =
      locPartitionSum C₁ S * locPartitionSum C₀ T := by
  calc
    _ = ∑ P ∈ locPartitions S, ∑ Q ∈ locPartitions T,
        (∏ U ∈ P, C₁ U) * ∏ U ∈ Q, C₀ U := Finset.sum_product _ _ (pairWeight C₀ C₁)
    _ = _ := by
      unfold locPartitionSum
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun P _ => (Finset.mul_sum _ _ _).symm

private theorem sum_join (C₀ C₁ : Finset A → ℝ) {S : Finset A} {a : A} {Q : Pair A}
    (hQ : Q ∈ locSwitchComponents S a) :
    (∑ B ∈ offPartitions S Q, pairWeight C₀ C₁ (join Q B)) =
      let R := S \ Q.1.biUnion id
      locPartitionSum C₁ R * locPartitionSum C₀ R * pairWeight C₀ C₁ Q := by
  calc
    _ = (∑ B ∈ offPartitions S Q, pairWeight C₀ C₁ B) * pairWeight C₀ C₁ Q := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun B hB => ?_
      obtain ⟨hd₁, hd₀⟩ := join_disjoint hQ hB
      simp only [pairWeight, join, Finset.prod_union hd₁, Finset.prod_union hd₀]
      ac_rfl
    _ = _ := by rw [offPartitions, sum_partition_pairs]

private theorem sum_reindex (C₀ C₁ : Finset A → ℝ) {S : Finset A} {a : A} (ha : a ∈ S) :
    (∑ Q ∈ locSwitchComponents S a, ∑ B ∈ offPartitions S Q, pairWeight C₀ C₁ (join Q B)) =
      ∑ P ∈ partitionPairs S (S.erase a), pairWeight C₀ C₁ P := by
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun i _ => join i.1 i.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    have ⟨hQ, hB⟩ := Finset.mem_sigma.mp hi
    exact join_partitions hQ hB
  · intro i hi j hj heq
    have ⟨hiQ, hiB⟩ := Finset.mem_sigma.mp hi
    have ⟨hjQ, hjB⟩ := Finset.mem_sigma.mp hj
    obtain ⟨hQ, hB⟩ := join_injective hiQ hjQ hiB hjB heq
    exact Sigma.ext hQ (heq_of_eq hB)
  · intro P hP
    obtain ⟨Q, hQ, B, hB, heq⟩ := join_surjective hP ha
    exact ⟨⟨Q, B⟩, Finset.mem_sigma.mpr ⟨hQ, hB⟩, heq⟩

end

end LocSwitchGlue

open Classical LocSwitchGlue in
/-- Regroup the two partition sums by the component of the part containing `a` (L2943–L2945). -/
theorem LocSwitchGlue.proof : LocSwitchGlue.Stmt := by
  intro A _ C₀ C₁ S a ha
  exact (sum_partition_pairs C₀ C₁ S (S.erase a)).symm.trans
    ((sum_reindex C₀ C₁ ha).symm.trans (Finset.sum_congr rfl fun _ hQ => sum_join C₀ C₁ hQ))

/-- Apply the regrouping in both copy orders and subtract (L2939–L2950). -/
theorem LocSwitching.proof : LocSwitching.Stmt :=
  locSwitchingAssembly LocSwitchGlue.proof

end SigmaModel
