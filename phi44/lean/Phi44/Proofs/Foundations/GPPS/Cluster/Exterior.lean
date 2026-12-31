module

public import Phi44.Proofs.Foundations.GPPS.Cluster.Labels

/-! # Exterior parts of infinite clusters after removing a finite lift -/

open Set Relation

namespace Phi44.Proofs.GPPSCluster

open Phi44.GPPS Phi44.Proofs.GPPSLimit

/-- Decompose a path at its final entrance into Z. -/
public theorem connectedIn_last_entrance {W Z : Set ClusterVertex} {q : ClusterPair}
    {u v : ClusterVertex} (h : CurrentConnectedIn W q u v) (hv : v ∈ Z) :
    CurrentConnectedIn (W ∩ Z) q u v ∨
      ∃ a b, a ∉ Z ∧ CurrentConnectedIn W q u a ∧ ClusterAdj q a b ∧
        CurrentConnectedIn (W ∩ Z) q b v := by
  obtain ⟨hu, _, huw, _, hp⟩ := h
  induction hp with
  | refl => exact Or.inl (connectedIn_refl hu ⟨huw, hv⟩)
  | @tail a b hp hab ih =>
    obtain ⟨haw, hbw, hab⟩ := hab
    obtain ⟨ha', hb', e⟩ := hab
    have hab : ClusterAdj q a b := ⟨ha', hb', e⟩
    by_cases haz : a ∈ Z
    · have hstep := connectedIn_of_adj hab (W := W ∩ Z) ⟨haw, haz⟩ ⟨hbw, hv⟩
      rcases ih haz ha' haw with h | ⟨c, d, hc, hu, hcd, hd⟩
      · exact Or.inl (connectedIn_trans h hstep)
      · exact Or.inr ⟨c, d, hc, hu, hcd, connectedIn_trans hd hstep⟩
    · exact Or.inr ⟨a, b, haz, ⟨hu, ha', huw, haw, hp⟩, hab,
        connectedIn_refl hb' ⟨hbw, hv⟩⟩

/-- Decompose a path starting in Z and ending outside it at its first
exit from Z. -/
public theorem connectedIn_first_exit {W Z : Set ClusterVertex} {q : ClusterPair}
    {u v : ClusterVertex} (h : CurrentConnectedIn W q u v) (hu : u ∈ Z) (hv : v ∉ Z) :
    ∃ a b, b ∉ Z ∧ CurrentConnectedIn (W ∩ Z) q u a ∧ ClusterAdj q a b ∧
      CurrentConnectedIn W q b v := by
  rcases connectedIn_last_entrance (connectedIn_symm h) hu with h' | ⟨b, a, hb, hvb, hba, hau⟩
  · exact (hv h'.2.2.1.2).elim
  · exact ⟨a, b, hb, connectedIn_symm hau, cluster_adj_symm q hba, connectedIn_symm hvb⟩

/-- For an infinite component meeting a finite lift, there is an
infinite exterior component attached by one edge to that lift. -/
public theorem infinite_external_branch {q : ClusterPair} (hq : HasLatticeSupport q)
    (S : Finset Site) {u : ClusterVertex} (hu : InInfiniteCluster q u) :
    (infiniteIn (siteLift (↑S : Set Site))ᶜ q u) ∨
      ∃ a b, a ∈ siteLift (↑S : Set Site) ∧ CurrentConnected q u a ∧ ClusterAdj q a b ∧
        infiniteIn (siteLift (↑S : Set Site))ᶜ q b := by
  classical
  let W := siteLift (↑S : Set Site)
  let T := S.biUnion latticeNeighbours
  let B := {b | ∃ a ∈ W, CurrentConnected q u a ∧ ClusterAdj q a b ∧ b ∉ W}
  have hB : B.Finite := by
    refine (finite_lift_vertices hq T).subset ?_
    rintro b ⟨a, ha, _, hab, hb⟩
    obtain ⟨x, p, rfl⟩ := cluster_vertex_some hab.1
    obtain ⟨y, r, rfl⟩ := cluster_vertex_some hab.2.1
    change x ∈ S at ha
    change y ∉ S at hb
    have hxy : x ≠ y := fun h => hb (h ▸ ha)
    exact ⟨Finset.mem_biUnion.mpr ⟨x, ha, neighbour_of_cluster_adj hq hxy hab⟩, hab.2.1⟩
  by_contra! h
  apply hu
  let extComponent (v : ClusterVertex) := {w | CurrentConnectedIn Wᶜ q v w}
  have hfin : (W ∩ (clusterGraph q).vertices ∪
      (extComponent u ∪ ⋃ b ∈ B, extComponent b)).Finite := by
    have hfu : (extComponent u).Finite := not_infinite.mp h.1
    refine (finite_lift_vertices hq S).union (hfu.union (hB.biUnion ?_))
    rintro b ⟨a, ha, hua, hab, _⟩
    exact not_infinite.mp (h.2 a b ha hua hab)
  refine hfin.subset ?_
  intro v hv
  have hc : CurrentConnected q u v := hv
  by_cases hvw : v ∈ W
  · exact Or.inl ⟨hvw, hc.2.1⟩
  · refine Or.inr ?_
    have hvc : v ∈ Wᶜ := hvw
    rcases connectedIn_last_entrance (W := univ) hc hvc with h' | ⟨a, b, ha, hua, hab, hb⟩
    · exact Or.inl (by simpa only [extComponent, mem_ofPred_eq, univ_inter] using h')
    · have hb' : CurrentConnectedIn Wᶜ q b v := by simpa only [univ_inter] using hb
      exact Or.inr (mem_iUnion₂.mpr ⟨b, ⟨a, not_not.mp ha, hua, hab, hb'.2.2.1⟩, hb'⟩)

end Phi44.Proofs.GPPSCluster
