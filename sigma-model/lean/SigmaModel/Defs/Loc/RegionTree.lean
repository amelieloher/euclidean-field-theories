module

public import SigmaModel.Defs.Loc.Regions
public import SigmaModel.Statements.Bg.Polymer.TreeJoining

/-! u.s89.partition and e.loc.tree (L2897-L2930). -/

@[expose] public section

namespace SigmaModel

/-- A raw cover key, a set of optional incidences, and the subset used in its difference (L2900). -/
abbrev LocCoverLabel (G : Type) :=
  (Finset G × Finset (EdgeOf G)) × Finset (Finset G) × Finset (Finset G)

/-- A component tree has region vertices and cover-label vertices (L2912). -/
abbrev LocTreeVertex (G : Type) := Finset G ⊕ LocCoverLabel G

open Classical in
/-- All admissible vertices. The optional incidences only use regions touching the support.
Each assigned bond in a nonzero weight also supplies a compulsory incidence. -/
noncomputable def locTreeVertices {G : Type} [Fintype G] (A : Finset (Finset G)) :
    Finset (LocTreeVertex G) :=
  (A.image Sum.inl) ∪ (Finset.univ.filter fun v : LocTreeVertex G =>
    match v with
    | .inl _ => False
    | .inr l => l.2.2 ⊆ l.2.1 ∧ l.2.1 ⊆ A ∧
      ∀ a ∈ l.2.1, (a ∩ l.1.1).Nonempty)

open Classical in
/-- Possible edges in a tree, enlarged to all support intersections for the majorant (L2924). -/
def locTreeOverlap {G : Type} (v w : LocTreeVertex G) : Prop :=
  match v, w with
  | .inl _, .inl _ => False
  | .inl A, .inr l | .inr l, .inl A => (A ∩ l.1.1).Nonempty
  | .inr l, .inr k => (l.1.1 ∩ k.1.1).Nonempty

/-- The label list is finite on a torus. The supremum of one weight is used only when
`WeightFamily.IsRegular` gives boundedness. -/
noncomputable def locWeightSup {G : Type} {n : ℕ} (K : WeightFamily ℝ n G)
    (P : Finset G) (J : Finset (EdgeOf G)) : ℝ := sSup (Set.range fun q => |K P J q|)

open Classical in
/-- Sum of the cross-cut and overlap tree weights over the fixed common list of vertex sets.
Extra intersections are allowed in the graph bounding the sum (L2912, L2924). -/
noncomputable def locTreeSum {G : Type} [Fintype G] (A : Finset (Finset G))
    (root : Finset G) (weight : LocTreeVertex G → ℝ) : ℝ :=
  let graph := SimpleGraph.fromRel (locTreeOverlap (G := G))
  ∑ D ∈ (locTreeVertices A).powerset.filter (fun D => Sum.inl root ∈ D),
    (Bg.Polymer.spanningTreeCount (graph.induce (D : Set (LocTreeVertex G))) : ℝ) *
      ∏ v ∈ D, weight v

open Classical in
/-- Region set of a component term (L2906-L2908). -/
noncomputable def locTreeRegions {G : Type} (D : Finset (LocTreeVertex G)) : Finset (Finset G) :=
  D.biUnion fun v => match v with
    | .inl a => {a}
    | .inr _ => ∅

open Classical in
/-- A component tests its regions and label supports. A label may also read the boundary
of a region filled in evaluating its weight, including a region outside the component (L2960). -/
def locTreeReadout {G : Type} [AddCommGroup G] (T : Periods G)
    (A : Finset (Finset G)) (D : Finset (LocTreeVertex G)) : Set G :=
  {x | ∃ v ∈ D, match v with
    | .inl a => x ∈ a
    | .inr l => x ∈ l.1.1 ∨ ∃ a ∈ A, (a ∩ l.1.1).Nonempty ∧ x ∈ T.locBoundary a}

/-- Small perturbations use a common set of marks (L2878). The maximum site displacement
implies the stated chord variation by the triangle inequality. -/
def LocRegionNear {G : Type} {n : ℕ} (q q' : Config G n) (ε u : ℝ) : Prop :=
  ∀ x, ‖(q' x : Amb n) - q x‖ ≤ ε * u / 8

end SigmaModel
