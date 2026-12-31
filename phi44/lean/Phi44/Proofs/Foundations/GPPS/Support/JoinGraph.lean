module

public import Phi44.Proofs.Foundations.GPPS.Support.CurrentPath

/-! # Connectivity when two graph supports meet in one vertex

Walks can pass from one side to the other only through the common vertex.
In particular that vertex is the only one lying on a simple path between
marks on each side.
-/

@[expose] public section

namespace Phi44.Proofs.GPPSSupport

def onMarkedPath {V : Type} (G : SimpleGraph V) (S : Finset V) (x : V) : Prop :=
  ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ ∃ p : G.Walk u v, p.IsPath ∧ x ∈ p.support

private theorem project_reachable {V : Type} {G H : SimpleGraph V}
    (A B : Set V) (x : V)
    (hG : ∀ ⦃u v⦄, G.Adj u v → u ∈ A ∧ v ∈ A)
    (hH : ∀ ⦃u v⦄, H.Adj u v → u ∈ B ∧ v ∈ B)
    (hAB : ∀ z ∈ A, z ∈ B → z = x) {u v : V} (h : (G ⊔ H).Reachable u v) :
    (by classical exact G.Reachable (if u ∈ A then u else x) (if v ∈ A then v else x)) := by
  classical
  simp only [SimpleGraph.reachable_iff_reflTransGen] at h ⊢
  let f (z : V) := if z ∈ A then z else x
  have hf (a b : V) (hab : (G ⊔ H).Adj a b) : Relation.ReflTransGen G.Adj (f a) (f b) := by
    rcases hab with hab | hab
    · simpa only [f, ite_eq_left (hG hab).1, ite_eq_left (hG hab).2] using
        Relation.ReflTransGen.single hab
    · have hEq (z : V) (hz : z ∈ B) : f z = x := by
        by_cases hzA : z ∈ A
        · rw [show f z = z from ite_eq_left hzA, hAB z hzA hz]
        · exact ite_eq_right hzA
      rw [hEq a (hH hab).1, hEq b (hH hab).2]
  exact Relation.ReflTransGen.lift' f (fun a b hab => hf a b hab) u v h

theorem join_reachable_same {V : Type} {G H : SimpleGraph V}
    (A B : Set V) (x : V)
    (hG : ∀ ⦃u v⦄, G.Adj u v → u ∈ A ∧ v ∈ A)
    (hH : ∀ ⦃u v⦄, H.Adj u v → u ∈ B ∧ v ∈ B)
    (hAB : ∀ z ∈ A, z ∈ B → z = x) {u v : V} (hu : u ∈ A) (hv : v ∈ A) :
    (G ⊔ H).Reachable u v ↔ G.Reachable u v := by
  classical
  constructor
  · intro h
    simpa only [ite_eq_left hu, ite_eq_left hv] using project_reachable A B x hG hH hAB h
  · rintro ⟨p⟩
    exact ⟨p.mapLe le_sup_left⟩

theorem join_reachable_across {V : Type} {G H : SimpleGraph V}
    (A B : Set V) (x : V)
    (hG : ∀ ⦃u v⦄, G.Adj u v → u ∈ A ∧ v ∈ A)
    (hH : ∀ ⦃u v⦄, H.Adj u v → u ∈ B ∧ v ∈ B)
    (hAB : ∀ z ∈ A, z ∈ B → z = x) {u v : V} (hu : u ∈ A) (hu' : u ∉ B)
    (hv : v ∈ B) (hv' : v ∉ A) :
    (G ⊔ H).Reachable u v ↔ G.Reachable u x ∧ H.Reachable x v := by
  classical
  constructor
  · intro h
    have h' : (H ⊔ G).Reachable u v := (sup_comm G H) ▸ h
    exact ⟨by simpa only [ite_eq_left hu, ite_eq_right hv'] using
      project_reachable A B x hG hH hAB h,
      by simpa only [ite_eq_right hu', ite_eq_left hv] using
        project_reachable B A x hH hG (fun z hzB hzA => hAB z hzA hzB) h'⟩
  · rintro ⟨⟨p⟩, ⟨q⟩⟩
    exact ⟨(p.mapLe le_sup_left).append (q.mapLe le_sup_right)⟩

theorem onMarkedPath_join_mem {V : Type} {G H : SimpleGraph V}
    (A B : Set V) (x : V)
    (hG : ∀ ⦃u v⦄, G.Adj u v → u ∈ A ∧ v ∈ A)
    (hH : ∀ ⦃u v⦄, H.Adj u v → u ∈ B ∧ v ∈ B)
    (hAB : ∀ z ∈ A, z ∈ B → z = x) {S : Finset V} (hS : ∀ z ∈ S, z ∈ A)
    {z : V} (hz : onMarkedPath (G ⊔ H) S z) : z ∈ A := by
  obtain ⟨u, hu, v, hv, _, p, hp, hpz⟩ := hz
  apply path_stays_on_side A x (G := G ⊔ H) _ p hp (hS u hu) (hS v hv) z hpz
  intro a b ha hb hab
  rcases hab with hab | hab
  · exact (hb (hG hab).2).elim
  · exact hAB a ha (hH hab).1

theorem onMarkedPath_map {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : V ↪ W) (he : ∀ ⦃u v⦄, G.Adj u v → H.Adj (e u) (e v))
    {S : Finset V} {T : Finset W} (hS : ∀ z ∈ S, e z ∈ T)
    {x : V} (hx : onMarkedPath G S x) :
    onMarkedPath H T (e x) := by
  obtain ⟨u, hu, v, hv, hne, p, hp, hpz⟩ := hx
  let f : G →g H := ⟨e, fun h => he h⟩
  refine ⟨e u, hS u hu, e v, hS v hv, e.injective.ne hne, p.map f, ?_, ?_⟩
  · apply SimpleGraph.Walk.IsPath.mk'
    rw [SimpleGraph.Walk.support_map]
    exact hp.support_nodup.map e.injective
  · rw [SimpleGraph.Walk.support_map]
    exact List.mem_map.mpr ⟨x, hpz, rfl⟩

end Phi44.Proofs.GPPSSupport
