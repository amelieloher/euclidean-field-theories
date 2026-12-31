module

public import SigmaModel.Defs.Replace.Energy

/-!
# b.cpt.dyadic-triangulation (P2:L1385–1393)
Use dyadic lattice squares with hanging midpoints instead of triangles.
The mesh certificate lists the actual geometry needed by the extension;
all its properties are obligations of the mesh existence statement.
-/

@[expose] public section

open SigmaModel.Compact

namespace SigmaModel.Replace

noncomputable section

structure MeshCell where
  origin : Site 0 0
  side : ℕ
deriving DecidableEq

def MeshCell.sites (c : MeshCell) : Finset (Site 0 0) :=
  square c.origin (c.side+1)

def MeshCell.boundary (c : MeshCell) : Finset (Site 0 0) :=
  c.sites \ square (c.origin + (1,1)) (c.side-1)

def MeshCell.bonds (c : MeshCell) : Finset (Bond 0) := insideBonds c.sites

structure MeshSegment where
  start : Site 0 0
  dir : Fin 2
  len : ℕ
deriving DecidableEq

def MeshSegment.tip (s : MeshSegment) : Site 0 0 :=
  s.start + s.len • step 0 0 s.dir

def MeshSegment.sites (s : MeshSegment) : Finset (Site 0 0) :=
  (Finset.range (s.len+1)).image fun t => s.start + t • step 0 0 s.dir

def MeshSegment.bonds (s : MeshSegment) : Finset (Bond 0) :=
  (Finset.range s.len).image fun t => (s.start + t • step 0 0 s.dir, s.dir)

/-- A simple path of outer boundary bonds; length zero is allowed. -/
def ArcJoins (A : Finset (Bond 0)) (x y : Site 0 0) : Prop :=
  ∃ (k : ℕ) (f : Fin (k+1) → Site 0 0), Function.Injective f ∧
    f 0 = x ∧ f (Fin.last k) = y ∧
    ∀ i : Fin k, ∃ e ∈ A,
      (e.1 = f i.castSucc ∧ e.tip = f i.succ) ∨
      (e.tip = f i.castSucc ∧ e.1 = f i.succ)

/-- Finite square mesh and its projected boundary arcs, P2:L1385–1393.
Adjacent cells may share a subdivided side. All segments are oriented in
the positive coordinate direction, so their lattice edge maps are shared. -/
structure Mesh (N : ℕ) where
  cells : Finset MeshCell
  segments : MeshCell → Finset MeshSegment
  projection : Site 0 0 → Site 0 0
  arcs : MeshCell → Finset (Bond 0)

def Mesh.ValidGeometry {N : ℕ} (G : Mesh N) (C : ℝ) : Prop :=
  let outer : MeshCell := ⟨0,N⟩
  (∀ c ∈ G.cells, c.sites ⊆ outer.sites ∧ (∃ k : ℕ, c.side = 2^k) ∧
    c.side ≤ N ∧ (G.segments c).card ≤ 8 ∧
    (∀ y ∈ c.sites, ∃ z ∈ outer.boundary, siteDist y z ≤ 2*c.side)) ∧
  (∀ e ∈ outer.bonds, ∃ c ∈ G.cells, e ∈ c.bonds) ∧
  (∀ c ∈ G.cells, ∀ c' ∈ G.cells, c ≠ c' →
    c.sites ∩ c'.sites ⊆ c.boundary ∩ c'.boundary) ∧
  (∀ c ∈ G.cells, ∀ s ∈ G.segments c,
    0 < s.len ∧ c.side ≤ 2*s.len ∧ s.len ≤ c.side ∧ s.sites ⊆ c.boundary) ∧
  (∀ c ∈ G.cells, ∀ e ∈ insideBonds c.boundary, ∃ s ∈ G.segments c, e ∈ s.bonds) ∧
  (∀ c ∈ G.cells, ∀ y ∈ c.boundary, ∃ s ∈ G.segments c, y ∈ s.sites) ∧
  (∀ c ∈ G.cells, ∀ c' ∈ G.cells, ∀ s ∈ G.segments c, ∀ t ∈ G.segments c',
    s ≠ t → ∀ y ∈ s.sites ∩ t.sites,
      (y = s.start ∨ y = s.tip) ∧ (y = t.start ∨ y = t.tip)) ∧
  (∀ c ∈ G.cells, ∀ s ∈ G.segments c, ∀ y ∈ s.sites ∩ outer.boundary,
    y = s.start ∨ y = s.tip) ∧
  ∀ h : ℕ, 0 < h → ((G.cells.filter fun c => c.side = h).card : ℝ) ≤ C*N/h

def Mesh.ValidProjection {N : ℕ} (G : Mesh N) (C : ℝ) : Prop :=
  let outer : MeshCell := ⟨0,N⟩
  (∀ c ∈ G.cells,
    G.arcs c ⊆ insideBonds outer.boundary ∧ ((G.arcs c).card : ℝ) ≤ C*c.side) ∧
  (∀ c ∈ G.cells, ∀ s ∈ G.segments c,
    G.projection s.start ∈ outer.boundary ∧ G.projection s.tip ∈ outer.boundary ∧
    ArcJoins (G.arcs c) (G.projection s.start) (G.projection s.tip)) ∧
  (∀ y ∈ outer.boundary, G.projection y = y) ∧
  ∀ h : ℕ, ∀ e : Bond 0,
    ((G.cells.filter fun c => c.side = h ∧ e ∈ G.arcs c).card : ℝ) ≤ C

def Mesh.Valid {N : ℕ} (G : Mesh N) (C : ℝ) : Prop :=
  G.ValidGeometry C ∧ G.ValidProjection C

end
end SigmaModel.Replace
