module

public import Phi44.Proofs.Foundations.GPPS.Cluster.Paths
public import Phi44.Proofs.Foundations.GPPS.Cluster.Forest

/-! # Contracting connected lifts in a finite induced graph -/

open Set Relation

namespace Phi44.Proofs.GPPSCluster

open Phi44.GPPS

/-- Adjacency after identifying the vertices in each fiber of f. -/
@[expose] public def contraction {A B : Type} (R : A → A → Prop) (hR : ∀ a b, R a b → R b a)
    (f : A → B) : SimpleGraph B where
  Adj x y := x ≠ y ∧ ∃ a b, f a = x ∧ f b = y ∧ R a b
  symm := ⟨fun _ _ ⟨h, a, b, ha, hb, hr⟩ => ⟨h.symm, b, a, hb, ha, hR _ _ hr⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

public theorem contraction_reachable {A B : Type} {R : A → A → Prop}
    (hR : ∀ a b, R a b → R b a) (f : A → B) {u v : A} (h : ReflTransGen R u v) :
    (contraction R hR f).Reachable (f u) (f v) := by
  classical
  rw [SimpleGraph.reachable_iff_reflTransGen]
  apply ReflTransGen.lift' f _ _ _ h
  intro a b hab
  change ReflTransGen (contraction R hR f).Adj (f a) (f b)
  by_cases he : f a = f b
  · rw [he]
  · exact .single ⟨he, a, b, rfl, rfl, hab⟩

/-- A path avoiding a contracted vertex can be lifted by joining the
incoming and outgoing endpoints within their other fibers. -/
public theorem contraction_lift_avoiding {A B : Type} {R : A → A → Prop}
    (hR : ∀ a b, R a b → R b a) (f : A → B) {x : B}
    (hf : ∀ a b, f a = f b → f a ≠ x →
      ReflTransGen (fun u v => f u ≠ x ∧ f v ≠ x ∧ R u v) a b)
    {u v : A} (hu : f u ≠ x)
    (h : ReflTransGen (avoidsVertex (contraction R hR f) x) (f u) (f v)) :
    ReflTransGen (fun u v => f u ≠ x ∧ f v ≠ x ∧ R u v) u v := by
  generalize he : f v = z at h
  induction h generalizing v with
  | refl => exact hf _ _ he.symm hu
  | @tail y z _ h₁ ih =>
    obtain ⟨hy, hz, _, a, b, ha, hb, hab⟩ := h₁
    have hu' := ih ha
    have hab' : f a ≠ x ∧ f b ≠ x ∧ R a b := ⟨ha ▸ hy, hb ▸ hz, hab⟩
    exact (hu'.tail hab').trans (hf b v (hb.trans he.symm) hab'.2.1)

/-- The type of actual vertices inside the induced region W. -/
public abbrev InducedVertices (q : ClusterPair) (W : Set ClusterVertex) :=
  {u : ClusterVertex // u ∈ W ∧ u ∈ (clusterGraph q).vertices}

public theorem connectedIn_to_subtype {q : ClusterPair} {W : Set ClusterVertex}
    (u v : InducedVertices q W) (h : CurrentConnectedIn W q u.val v.val) :
    ReflTransGen (fun a b : InducedVertices q W => ClusterAdj q a.val b.val) u v := by
  obtain ⟨_, _, _, _, hp⟩ := h
  generalize he : v.val = z at hp
  induction hp generalizing v with
  | refl =>
    obtain rfl : v = u := Subtype.ext he
    exact .refl
  | @tail a b _ hab ih =>
    obtain ⟨ha, _, ha', hb', e⟩ := hab
    let a' : InducedVertices q W := ⟨a, ha, ha'⟩
    exact (ih a' ha' ha rfl).tail (show ClusterAdj q a'.val v.val from he ▸ ⟨ha', hb', e⟩)

public theorem connectedIn_of_subtype_avoiding {q : ClusterPair} {W Z : Set ClusterVertex}
    {B : Type} (f : InducedVertices q W → B) (x : B)
    (hZ : ∀ u, f u ≠ x → u.val ∈ Z) {u v : InducedVertices q W}
    (hu : f u ≠ x) (hv : f v ≠ x)
    (h : ReflTransGen (fun a b => f a ≠ x ∧ f b ≠ x ∧ ClusterAdj q a.val b.val) u v) :
    CurrentConnectedIn Z q u.val v.val :=
  ⟨u.2.2, v.2.2, hZ _ hu, hZ _ hv,
    ReflTransGen.lift Subtype.val (fun a b h' => ⟨hZ a h'.1, hZ b h'.2.1, h'.2.2⟩) u v h⟩

end Phi44.Proofs.GPPSCluster
