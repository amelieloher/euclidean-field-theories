module

public import Phi44.Proofs.Foundations.GPPS.Cluster.Paths
public import Phi44.Proofs.Foundations.GPPS.Limit.Incident

/-! # Local finiteness of the labelled clusters on the lattice -/

open Set

namespace Phi44.Proofs.GPPSCluster

open Phi44.GPPS Phi44.Proofs.GPPSLimit

public theorem active_port_copy {q : ClusterPair} (hq : HasLatticeSupport q)
    {x : Site} {p : ColouredPort Site} (hp : IsActivePort q x p) :
    ∃ (y : Site) (i : ℕ), y ∈ latticeNeighbours x ∧ p.2 = .inl (some y, i) ∧
      i < (if p.1 then q.1.2 else q.1.1) s(some x, some y) := by
  obtain ⟨c, p⟩ := p
  cases p with
  | inr i =>
    have h : i < (if c then (0 : Moment Site) x else (0 : Moment Site) x) := hp.2
    cases c <;> exact (Nat.not_lt_zero i h).elim
  | inl v =>
    obtain ⟨y, i⟩ := v
    cases y with
    | none => exact Bool.noConfusion (show false = true from hp.2.1)
    | some y =>
      have hi : i < (if c then q.1.2 else q.1.1) s(some x, some y) := hp.2.2.2
      have hne : q.1.1 s(some x, some y) ≠ 0 ∨ q.1.2 s(some x, some y) ≠ 0 := by
        cases c
        · exact Or.inl (Nat.ne_of_gt ((Nat.zero_le i).trans_lt hi))
        · exact Or.inr (Nat.ne_of_gt ((Nat.zero_le i).trans_lt hi))
      obtain ⟨z, k, he⟩ := hq _ hne
      have hy : y ∈ latticeNeighbours x := by
        rcases Sym2.eq_iff.mp he with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact (mem_latticeNeighbours x y).mpr ⟨k, Or.inl
            ((Option.some.inj hb).trans (congrArg (· + unitVec k) (Option.some.inj ha).symm))⟩
        · exact (mem_latticeNeighbours x y).mpr ⟨k, Or.inr
            (eq_sub_of_add_eq ((congrArg (· + unitVec k) (Option.some.inj hb)).trans (Option.some.inj ha).symm))⟩
      exact ⟨y, i, hy, rfl, hi⟩

private noncomputable def copyLabels (q : ClusterPair) (x y : Site) (c : Bool) :
    Finset ClusterVertex := by
  classical
  exact (Finset.range ((if c then q.1.2 else q.1.1) s(some x, some y))).image
    fun i => some (x, (c, .inl (some y, i)))

private theorem mem_copyLabels {q : ClusterPair} {x y : Site} {c : Bool} {u : ClusterVertex} :
    u ∈ copyLabels q x y c ↔
      ∃ i < (if c then q.1.2 else q.1.1) s(some x, some y),
        u = some (x, (c, .inl (some y, i))) := by
  classical
  simp only [copyLabels, Finset.mem_image, Finset.mem_range]
  exact exists_congr fun _ => and_congr_right fun _ => eq_comm

/-- All active labels at one site, enumerated by the four directions,
the signs, the colours and the bond-copy indices. -/
public noncomputable def siteLabels (q : ClusterPair) (x : Site) : Finset ClusterVertex := by
  classical
  exact (Finset.univ : Finset (Fin 4)).biUnion fun k =>
    copyLabels q x (x + unitVec k) false ∪ copyLabels q x (x + unitVec k) true ∪
      copyLabels q x (x - unitVec k) false ∪ copyLabels q x (x - unitVec k) true

public theorem mem_siteLabels {q : ClusterPair} (hq : HasLatticeSupport q) {x : Site}
    {p : ColouredPort Site} (hp : IsActivePort q x p) : some (x, p) ∈ siteLabels q x := by
  classical
  obtain ⟨y, i, hy, hp', hi⟩ := active_port_copy hq hp
  obtain ⟨k, rfl | rfl⟩ := (mem_latticeNeighbours _ _).mp hy
  all_goals
    obtain ⟨c, p⟩ := p
    change p = .inl (some _, i) at hp'
    subst p
    have hc (z : Site) (hi' : i < (if c then q.1.2 else q.1.1) s(some x, some z)) :
        some (x, (c, Sum.inl (some z, i))) ∈ copyLabels q x z c :=
      mem_copyLabels.mpr ⟨i, hi', rfl⟩
    refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, ?_⟩
    simp only [Finset.mem_union]
    cases c
    · first | exact Or.inl (Or.inl (Or.inl (hc _ hi))) | exact Or.inl (Or.inr (hc _ hi))
    · first | exact Or.inl (Or.inl (Or.inr (hc _ hi))) | exact Or.inr (hc _ hi)

public theorem siteLabels_card_le (q : ClusterPair) (x : Site) :
    (siteLabels q x).card ≤ latticeDegree q x := by
  classical
  unfold siteLabels latticeDegree
  refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun k _ => ?_)
  have h (y : Site) (c : Bool) :
      (copyLabels q x y c).card ≤ (if c then q.1.2 else q.1.1) s(some x, some y) := by
    rw [copyLabels]
    exact Finset.card_image_le.trans_eq (Finset.card_range _)
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (h _ true))
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (h _ false))
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add (h _ false) (h _ true))

/-- The active labels over any finite set of sites form a finite set. -/
public theorem finite_lift_vertices {q : ClusterPair} (hq : HasLatticeSupport q)
    (S : Finset Site) : (siteLift (↑S : Set Site) ∩ (clusterGraph q).vertices).Finite := by
  classical
  refine (S.biUnion (siteLabels q)).finite_toSet.subset ?_
  rintro u ⟨hs, hu⟩
  obtain ⟨x, p, rfl⟩ := cluster_vertex_some hu
  exact Finset.mem_biUnion.mpr ⟨x, hs, mem_siteLabels hq hu⟩

/-- A graph edge can change its site only by one nearest-neighbour step. -/
public theorem neighbour_of_cluster_adj {q : ClusterPair} (hq : HasLatticeSupport q)
    {x y : Site} {p r : ColouredPort Site} (hxy : x ≠ y)
    (h : ClusterAdj q (some (x, p)) (some (y, r))) : y ∈ latticeNeighbours x := by
  have hh (a b : Site) (s t : ColouredPort Site) (hab : a ≠ b)
      (hs : IsActivePort q a s) (h : portLink q a s b t) : b ∈ latticeNeighbours a := by
    rcases h with ⟨h, _⟩ | ⟨_, _, _, rfl, _, _⟩
    · exact (hab h).elim
    · obtain ⟨z, i, hz, he, _⟩ := active_port_copy hq hs
      have hh := congrArg Prod.fst (Sum.inl.inj he)
      exact Option.some.inj hh ▸ hz
  obtain ⟨hp, hr, hp' | hr'⟩ := cluster_adj_iff.mp h
  · exact hh _ _ _ _ hxy hp hp'
  · obtain ⟨k, hk | hk⟩ := (mem_latticeNeighbours _ _).mp (hh _ _ _ _ hxy.symm hr hr')
    · exact (mem_latticeNeighbours _ _).mpr ⟨k, Or.inr (eq_sub_of_add_eq hk.symm)⟩
    · exact (mem_latticeNeighbours _ _).mpr ⟨k, Or.inl (eq_add_of_sub_eq hk.symm)⟩

end Phi44.Proofs.GPPSCluster
