module

public import SigmaModel.Proofs.Drift.MapRegularity.DiagramBound

/-!
# Connectivity of the Wick diagrams for `DriftMapRegularity`

L2300 and L2343. Star edges join the positions of each vertex.
Every external slot attaches at its source position, and one
cross contraction connects the roots of a pair of vertices.
-/

@[expose] public section

namespace SigmaModel.DriftMapRegularity

open Relation

theorem diagram_walk_reverse {V E : Type*} {src dst : E → V} {u v : V} :
    ReflTransGen (DiagramAdj src dst) u v → ReflTransGen (DiagramAdj src dst) v u := by
  intro h
  induction h with
  | refl => exact .refl
  | tail _ hed ih =>
    obtain ⟨e, he⟩ := hed
    rcases he with h | h
    · exact (ReflTransGen.single ⟨e, Or.inr ⟨h.2, h.1⟩⟩).trans ih
    · exact (ReflTransGen.single ⟨e, Or.inl ⟨h.2, h.1⟩⟩).trans ih

/-- The factor edges are the internal stars, the marked external legs, and the covariance pairs. -/
def wickGraphSrc {U I P G : Type*} (root : G → U) (group : U → G)
    (ext : I → U) (s : P → U) : U ⊕ I ⊕ P → U ⊕ I
  | .inl v => .inl (root (group v))
  | .inr (.inl i) => .inl (ext i)
  | .inr (.inr p) => .inl (s p)

def wickGraphDst {U I P : Type*} (t : P → U) : U ⊕ I ⊕ P → U ⊕ I
  | .inl v => .inl v
  | .inr (.inl i) => .inr i
  | .inr (.inr p) => .inl (t p)

private theorem vertex_walk_to_root {U I P G : Type*} (root : G → U)
    (group : U → G) (ext : I → U) (s t : P → U) (v : U ⊕ I) :
    ReflTransGen (DiagramAdj (wickGraphSrc root group ext s) (wickGraphDst t)) v
      (.inl (root (group (v.elim id ext)))) := by
  have star (u : U) :
      ReflTransGen (DiagramAdj (wickGraphSrc root group ext s) (wickGraphDst t))
        (.inl u) (.inl (root (group u))) :=
    ReflTransGen.single ⟨.inl u, Or.inr ⟨rfl, rfl⟩⟩
  cases v with
  | inl u => exact star u
  | inr i =>
    exact (ReflTransGen.single ⟨.inr (.inl i), Or.inr ⟨rfl, rfl⟩⟩).trans (star (ext i))

/-- The same proof covers any number of vertices once the roots are connected. -/
theorem wick_graph_of_root_walks {U I P G : Type*} (root : G → U) (group : U → G)
    (ext : I → U) (s t : P → U)
    (h : ∀ a b, ReflTransGen (DiagramAdj (wickGraphSrc root group ext s) (wickGraphDst t))
      (.inl (root a)) (.inl (root b))) :
    DiagramConnected (wickGraphSrc root group ext s) (wickGraphDst t) := by
  intro u v
  exact (vertex_walk_to_root root group ext s t u).trans
    ((h _ _).trans (diagram_walk_reverse (vertex_walk_to_root root group ext s t v)))

theorem wick_graph_single {U I P : Type*} (root : U) (ext : I → U) (s t : P → U) :
    DiagramConnected (wickGraphSrc (fun _ : Unit => root) (fun _ => ()) ext s)
      (wickGraphDst t) :=
  wick_graph_of_root_walks (fun _ => root) (fun _ => ()) ext s t fun _ _ => .refl

theorem wick_graph_joined {U I P : Type*} (root : Fin 2 → U) (group : U → Fin 2)
    (ext : I → U) (s t : P → U) (p : P) (hp : group (s p) ≠ group (t p)) :
    DiagramConnected (wickGraphSrc root group ext s) (wickGraphDst t) := by
  let R := DiagramAdj (wickGraphSrc root group ext s) (wickGraphDst t)
  have h₁ : ReflTransGen R (.inl (root (group (s p)))) (.inl (s p)) :=
    diagram_walk_reverse (vertex_walk_to_root root group ext s t (.inl (s p)))
  have h₂ : ReflTransGen R (.inl (s p)) (.inl (t p)) :=
    ReflTransGen.single ⟨.inr (.inr p), Or.inl ⟨rfl, rfl⟩⟩
  have h₃ : ReflTransGen R (.inl (t p)) (.inl (root (group (t p)))) :=
    vertex_walk_to_root root group ext s t (.inl (t p))
  have hj := h₁.trans (h₂.trans h₃)
  apply wick_graph_of_root_walks root group ext s t
  have hcases : (group (s p) = 0 ∧ group (t p) = 1) ∨
      (group (s p) = 1 ∧ group (t p) = 0) := by
    revert hp
    generalize group (s p) = a
    generalize group (t p) = b
    fin_cases a <;> fin_cases b <;> decide
  have h01 : ReflTransGen R (.inl (root 0)) (.inl (root 1)) := by
    rcases hcases with ⟨h₄, h₅⟩ | ⟨h₄, h₅⟩
    · rw [h₄, h₅] at hj
      exact hj
    · rw [h₄, h₅] at hj
      exact diagram_walk_reverse hj
  intro a b
  fin_cases a <;> fin_cases b
  · exact .refl
  · exact h01
  · exact diagram_walk_reverse h01
  · exact .refl

end SigmaModel.DriftMapRegularity
