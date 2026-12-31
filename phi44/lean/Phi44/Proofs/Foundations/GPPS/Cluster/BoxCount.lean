module

public import Phi44.Proofs.Foundations.GPPS.Cluster.Boxes
import Phi44.Proofs.Foundations.GPPS.Cluster.Contraction

/-! # The finite-volume trifurcation count, GPPS (5.14)

Contract the disjoint connected lifts strictly inside the counting box.
The marked separators have outlets at labels on the outer layer.
-/

open Set Relation
open scoped Classical

namespace Phi44.Proofs.GPPSCluster

open Phi44.GPPS Phi44.Proofs.GPPSLimit

private noncomputable def collapse {V I : Type} (W : I → Set V) (x : V) : I ⊕ V :=
  if h : ∃ i, x ∈ W i then .inl h.choose else .inr x

private theorem collapse_eq_inl {V I : Type} {W : I → Set V}
    (hd : Pairwise fun i j => Disjoint (W i) (W j)) (x : V) (i : I) :
    collapse W x = .inl i ↔ x ∈ W i := by
  unfold collapse
  split_ifs with h
  · have hh := h.choose_spec
    refine ⟨fun he => (Sum.inl.inj he) ▸ hh, fun hi => congrArg Sum.inl ?_⟩
    by_contra hn
    exact Set.disjoint_left.mp (hd hn) hh hi
  · exact iff_of_false (by simp) (fun hi => h ⟨i, hi⟩)

private theorem collapse_eq_inr {V I : Type} {W : I → Set V} {x y : V}
    (h : collapse W x = .inr y) : x = y := by
  unfold collapse at h
  split_ifs at h
  exact Sum.inr.inj h

private theorem branch_touches_interior {q : ClusterPair} (hq : HasLatticeSupport q)
    {r : ℕ} {W : Set ClusterVertex} (hW : W ⊆ siteLift (↑(box r) : Set Site))
    {u b : ClusterVertex} (hu : u ∈ W) (hb : b ∉ W)
    (h : CurrentConnectedIn (insert b W) q u b) :
    b ∈ siteLift (↑(box (r + 1)) : Set Site) := by
  obtain ⟨a, c, hc, huc, hac, hcb⟩ := connectedIn_first_exit h hu hb
  have he : c = b := (mem_insert_iff.mp hcb.2.2.1).resolve_right hc
  subst c
  obtain ⟨x, p, rfl⟩ := cluster_vertex_some hac.1
  obtain ⟨y, t, rfl⟩ := cluster_vertex_some hac.2.1
  have hx : x ∈ box r := hW huc.2.2.2.1.2
  change y ∈ box (r + 1)
  by_cases he : x = y
  · exact he ▸ box_mono (Nat.le_succ _) hx
  · exact neighbour_box_succ hx (neighbour_of_cluster_adj hq he hac)

private theorem branch_reaches_shell {q : ClusterPair} (hq : HasLatticeSupport q)
    {r : ℕ} {W : Set ClusterVertex} {b : ClusterVertex}
    (hb : b ∈ siteLift (↑(box (r + 1)) : Set Site)) (hi : infiniteIn Wᶜ q b) :
    ∃ t ∈ siteLift (↑(boxShell r) : Set Site),
      CurrentConnectedIn (Wᶜ ∩ siteLift (↑(box (r + 1)) : Set Site)) q b t := by
  let D := siteLift (↑(box (r + 1)) : Set Site)
  obtain ⟨v, hv, hn⟩ := hi.exists_notMem_finite (finite_lift_vertices hq (box (r + 1)))
  have hv' : CurrentConnectedIn Wᶜ q b v := hv
  obtain ⟨t, z, hz, hbt, htz, _⟩ := connectedIn_first_exit hv' hb
    (show v ∉ D from fun h => hn ⟨h, hv'.2.1⟩)
  obtain ⟨x, p, rfl⟩ := cluster_vertex_some htz.1
  obtain ⟨y, a, rfl⟩ := cluster_vertex_some htz.2.1
  have hx : x ∈ box (r + 1) := hbt.2.2.2.1.2
  have hy : y ∉ box (r + 1) := hz
  have hxy : x ≠ y := fun he => hy (he ▸ hx)
  exact ⟨_, mem_boxShell_of_exit hx hy (neighbour_of_cluster_adj hq hxy htz), hbt⟩

private theorem fiber_path {q : ClusterPair} {D : Set ClusterVertex} {I : Type}
    {W : I → Set ClusterVertex} (hD : ∀ i, W i ⊆ D)
    (hd : Pairwise fun i j => Disjoint (W i) (W j))
    (hCT : ∀ i, coarseTrifurcation (W i) q) :
    let V := InducedVertices q D
    let f := collapse (fun i => (Subtype.val : V → ClusterVertex) ⁻¹' W i)
    ∀ x : I ⊕ V, ∀ a b : V, f a = f b → f a ≠ x →
      ReflTransGen (fun u v => f u ≠ x ∧ f v ≠ x ∧ ClusterAdj q u.val v.val) a b := by
  intro V f x a b hab hx
  have hinl (i : I) (v : V) : f v = .inl i ↔ v.val ∈ W i :=
    collapse_eq_inl (fun _ _ hij => (hd hij).preimage _) v i
  cases hfa : f a with
  | inr w =>
    have hfb := hab.symm.trans hfa
    obtain rfl : a = b := (collapse_eq_inr hfa).trans (collapse_eq_inr hfb).symm
    exact .refl
  | inl i =>
    have hfa' := (hinl i a).mp hfa
    have hfb' := (hinl i b).mp (hab.symm.trans hfa)
    obtain ⟨u, _, hu, _⟩ := hCT i
    have hconn := connectedIn_trans (connectedIn_symm (hu a.val (connectedIn_refl a.2.2 hfa')))
      (hu b.val (connectedIn_refl b.2.2 hfb'))
    let K := InducedVertices q (W i)
    let incl (v : K) : V := ⟨v.val, hD i v.2.1, v.2.2⟩
    have hin (v : K) : f (incl v) ≠ x := ((hinl i (incl v)).mpr v.2.1).trans hfa.symm ▸ hx
    have hpath := connectedIn_to_subtype (⟨a.val, hfa', a.2.2⟩ : K)
      (⟨b.val, hfb', b.2.2⟩ : K) hconn
    exact ReflTransGen.lift incl (fun u v h => ⟨hin u, hin v, h⟩) _ _ hpath

/-- In a finite cube, the number of disjoint coarse trifurcation boxes
strictly inside is bounded by the total endpoint count on the outer layer. -/
public theorem coarse_boxes_card_le {q : ClusterPair} (hq : HasLatticeSupport q)
    (r : ℕ) {I : Type} [Fintype I] (S : I → Finset Site)
    (hS : ∀ i, S i ⊆ box r) (hd : Pairwise fun i j => Disjoint (S i) (S j))
    (hCT : ∀ i, coarseTrifurcation (siteLift (↑(S i) : Set Site)) q) :
    Fintype.card I ≤ ∑ x ∈ boxShell r, latticeDegree q x := by
  classical
  let W (i : I) := siteLift (↑(S i) : Set Site)
  let D := siteLift (↑(box (r + 1)) : Set Site)
  let V := InducedVertices q D
  let B0 := (boxShell r).biUnion (siteLabels q)
  let _ : Fintype V := (finite_lift_vertices hq (box (r + 1))).fintype
  let T : Finset (I ⊕ V) := Finset.univ.image Sum.inl
  let f : V → I ⊕ V := collapse (fun i => Subtype.val ⁻¹' W i)
  let B : Finset (I ⊕ V) := (Finset.univ.filter fun v : V => v.val ∈ B0).image f
  let R (u v : V) := ClusterAdj q u.val v.val
  have hR (u v : V) : R u v → R v u := cluster_adj_symm q
  let G := contraction R hR f
  have hW (i : I) : W i ⊆ siteLift (↑(box r) : Set Site) := by
    rintro (_ | ⟨x, p⟩) h
    · exact h.elim
    · exact hS i h
  have hD (i : I) : W i ⊆ D := by
    rintro (_ | ⟨x, p⟩) h
    · exact h.elim
    · exact box_mono (Nat.le_succ _) (hW i h)
  have hWD : Pairwise fun i j => Disjoint (W i) (W j) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    rintro (_ | ⟨x, p⟩) hi hj
    · exact hi
    · exact Finset.disjoint_left.mp (hd hij) hi hj
  have hinl (i : I) (v : V) : f v = .inl i ↔ v.val ∈ W i :=
    collapse_eq_inl (fun _ _ hij => (hWD hij).preimage _) v i
  have hcount : T.card ≤ B.card := by
    apply trifurcation_card_le G T B
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨u, hu, _, b, hb, hsep⟩ := hCT i
    let u' : V := ⟨u, hD i hu.2.2.1, hu.1⟩
    have hbD (k : Fin 3) : b k ∈ D :=
      branch_touches_interior hq (hW i) hu.2.2.1 (infiniteIn_connected (hb k).1).2.2.1 (hb k).2
    have hterm (k : Fin 3) : ∃ t ∈ siteLift (↑(boxShell r) : Set Site),
        CurrentConnectedIn ((W i)ᶜ ∩ D) q (b k) t :=
      branch_reaches_shell hq (hbD k) (hb k).1
    choose t ht hbt using hterm
    let t' (k : Fin 3) : V := ⟨t k, (hbt k).2.2.2.1.2, (hbt k).2.1⟩
    have htne (k : Fin 3) : f (t' k) ≠ .inl i :=
      fun h => (hbt k).2.2.2.1.1 ((hinl i _).mp h)
    refine ⟨f ∘ t', ?_, ?_⟩
    · intro k
      have htc : (t' k).val ∈ B0 := by
        obtain ⟨s, p, he⟩ := cluster_vertex_some (hbt k).2.1
        refine Finset.mem_biUnion.mpr ⟨s, by simpa [he, siteLift] using ht k, ?_⟩
        change t k ∈ siteLabels q s
        rw [he]
        have hact : t k ∈ (clusterGraph q).vertices := (hbt k).2.1
        rw [he] at hact
        exact mem_siteLabels hq hact
      refine ⟨Finset.mem_image.mpr ⟨t' k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, htc⟩, rfl⟩,
        htne k, ?_⟩
      have hdu : CurrentConnectedIn D q u (b k) := connectedIn_mono (hb k).2
        (fun v hv => (mem_insert_iff.mp hv).elim (fun h => h.symm ▸ hbD k) (fun h => hD i h))
      have hdt : CurrentConnectedIn D q u (t k) :=
        connectedIn_trans hdu (connectedIn_mono (hbt k) Set.inter_subset_right)
      have hrch := contraction_reachable hR f (connectedIn_to_subtype u' (t' k) hdt)
      have he : f u' = .inl i := (hinl i _).mpr hu.2.2.1
      exact he ▸ hrch
    · intro j k hjk h
      have hf := fiber_path hD hWD hCT (.inl i)
      have hpath := contraction_lift_avoiding hR f hf (htne j) h
      have hz (v : V) (hv : f v ≠ .inl i) : v.val ∈ (W i)ᶜ :=
        fun h => hv ((hinl i v).mpr h)
      have ht' := connectedIn_of_subtype_avoiding f (.inl i) hz (htne j) (htne k) hpath
      have hb' (j : Fin 3) := connectedIn_mono (hbt j) Set.inter_subset_left
      exact hsep hjk (connectedIn_trans (hb' j) (connectedIn_trans ht' (connectedIn_symm (hb' k))))
  have hT : T.card = Fintype.card I := by
    rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ]
  have hB : B.card ≤ B0.card := by
    refine Finset.card_image_le.trans ?_
    exact Finset.card_le_card_of_injOn Subtype.val (fun v hv => (Finset.mem_filter.mp hv).2)
      Subtype.val_injective.injOn
  have hB0 : B0.card ≤ ∑ x ∈ boxShell r, latticeDegree q x :=
    Finset.card_biUnion_le.trans (Finset.sum_le_sum fun x _ => siteLabels_card_le q x)
  exact hT ▸ hcount.trans (hB.trans hB0)

end Phi44.Proofs.GPPSCluster
