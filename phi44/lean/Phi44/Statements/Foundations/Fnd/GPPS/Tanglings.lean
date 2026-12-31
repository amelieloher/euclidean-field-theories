module

public import Phi44.Statements.Foundations.Fnd.GPPS.Ising
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-! # Local tangling laws and the switching principle -/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace Phi44.GPPS

/-- GPPS §§3.2 and 3.5.2, pp. 22 and 31–32. A finite partition is
encoded by its same-class Boolean matrix on the two disjoint label sets. -/
abbrev LocalTangling (s t : ℕ) := Fin s ⊕ Fin t → Fin s ⊕ Fin t → Bool

/-- GPPS §3.2, p. 22. Each class contains an even number of labels of each
colour, and the same-class relation is an equivalence relation. -/
def IsAdmissible {s t : ℕ} (p : LocalTangling s t) : Prop :=
  Equivalence (fun i j => p i j = true) ∧
    ∀ i, Even ((Finset.univ : Finset (Fin s)).filter (fun j => p i (.inl j) = true)).card ∧
      Even ((Finset.univ : Finset (Fin t)).filter (fun j => p i (.inr j) = true)).card

/-- GPPS Definition 3.33, pp. 31–32. The microscopic index carrying
each colour label. -/
def markIndex {s t : ℕ} (i : Fin s ⊕ Fin t) : ℕ :=
  i.elim Fin.val (fun j => s + j.val)

/-- GPPS Definition 3.33 and Lemma 3.35, pp. 31–32. The two independent
block currents have disjoint source sets. Their sum induces the
partition of the marked vertices by cluster connectivity. -/
noncomputable def blockTanglingMass (g lam : ℝ) (N s t : ℕ) (p : LocalTangling s t) : ℝ≥0∞ := by
  classical
  exact
    (∑' (n : Current (Fin N)) (m : Current (Fin N)),
      if ∀ (i j : Fin s ⊕ Fin t) (u v : Fin N), u.val = markIndex i → v.val = markIndex j →
          (p i j = true ↔ IsingConnected Finset.univ (n + m) u v) then
        isingWeight Finset.univ (blockMarks N 0 s) (blockCoupling g lam N) n *
          isingWeight Finset.univ (blockMarks N s t) (blockCoupling g lam N) m
      else 0) /
    (blockMass g lam N (blockMarks N 0 s) * blockMass g lam N (blockMarks N s t))

/-- GPPS Lemma 3.35, Corollary 3.40 and Remark 3.13, pp. 24 and 32–33.
The local laws are passed as a family of atom weights, with no choice of
subsequential limit. A common subsequence is used for the entire family. -/
abbrev TanglingFamily := (s t : ℕ) → LocalTangling s t → ℝ≥0∞

/-- GPPS Lemma 3.35 and Corollary 3.40, pp. 32–33. A simultaneous
subsequential limit of the two-colour laws on finite sets of labels. -/
def IsTanglingLimit (g lam : ℝ) (ρ : TanglingFamily) : Prop :=
  ∃ seq : ℕ → ℕ, StrictMono seq ∧ ∀ s t : ℕ, Even s → Even t →
    (∑ p : LocalTangling s t, ρ s t p) = 1 ∧
    (∀ p : LocalTangling s t, ρ s t p ≠ 0 → IsAdmissible p) ∧
    (∀ᶠ k in atTop, s + t ≤ seq k ∧ 0 < blockExchange g lam (seq k) ∧
      0 < blockMass g lam (seq k) (blockMarks (seq k) 0 s) ∧
      blockMass g lam (seq k) (blockMarks (seq k) 0 s) < ⊤ ∧
      0 < blockMass g lam (seq k) (blockMarks (seq k) s t) ∧
      blockMass g lam (seq k) (blockMarks (seq k) s t) < ⊤) ∧
    ∀ p : LocalTangling s t,
      Tendsto (fun k => blockTanglingMass g lam (seq k) s t p) atTop (𝓝 (ρ s t p))

/-- GPPS §3.2, pp. 21–23. External labels carry the other site and bond-copy
index. Internal labels carry the index of the moment insertion. -/
abbrev Port (V : Type) := (Option V × ℕ) ⊕ ℕ

/-- GPPS §3.2, p. 22. The marked points of a double current carry a colour
for their current or their source monomial. -/
abbrev ColouredPort (V : Type) := Bool × Port V

/-- GPPS §§3.2 and 5.2, pp. 22–23 and 49. Raw coordinates for the two currents
and local same-class matrices in a product measurable space. -/
abbrev TangledPair (V : Type) :=
  ((Edge (Option V) → ℕ) × (Edge (Option V) → ℕ)) ×
    (V → ColouredPort V → ColouredPort V → Bool)

/-- GPPS §3.2, pp. 21–23. The ordered list of labels of one colour at x.
The order enumerates each physical endpoint once and numbers internal
labels separately. The complete-block law is invariant under reordering
labels within a colour. -/
noncomputable def portList {V : Type} [Encodable V] (U : Finset V)
    (n : Current (Option V)) (A : Moment V) (x : V) : List (Port V) := by
  classical
  let keys := (insert (none : Option V) (U.image some)).image Encodable.encode
  let neighbors := (keys.sort (· ≤ ·)).filterMap (Encodable.decode (α := Option V))
  exact neighbors.flatMap (fun y =>
    if y = some x then [] else (List.range (n s(some x, y))).map (fun i => .inl (y, i))) ++
      (List.range (A x)).map Sum.inr

/-- GPPS §3.2, p. 22. The finite family of partitions on the blocks of
the larger volume, before extending them by zero. -/
abbrev LocalTanglings {V : Type} [Encodable V] (U : Finset V)
    (n m : Current (Option V)) (A B : Moment V) :=
  (x : U) → LocalTangling (portList U n A x).length (portList U m B x).length

/-- GPPS §3.2, pp. 22–23. Transport the numbered partition to the actual
labelled blocks. Off-block pairs carry no equivalence edge. -/
noncomputable def labelTanglings {V : Type} [Encodable V] (U : Finset V)
    (n m : Current (Option V)) (A B : Moment V) (τ : LocalTanglings U n m A B) :
    TangledPair V := by
  classical
  let index (x : U) (p : ColouredPort V) :
      Option (Fin (portList U n A x).length ⊕ Fin (portList U m B x).length) :=
    if p.1 then
      let i := (portList U m B x).idxOf p.2
      if hi : i < (portList U m B x).length then some (.inr ⟨i, hi⟩) else none
    else
      let i := (portList U n A x).idxOf p.2
      if hi : i < (portList U n A x).length then some (.inl ⟨i, hi⟩) else none
  exact ((n, m), fun x p q => if hx : x ∈ U then
    match index ⟨x, hx⟩ p, index ⟨x, hx⟩ q with
    | some i, some j => τ ⟨x, hx⟩ i j
    | _, _ => false
    else false)

/-- GPPS Theorem 3.12, p. 24. Conditional on the two currents, tanglings
at different blocks have independent laws, with product atom weight. -/
noncomputable def tanglingWeight {V : Type} [Encodable V] (ρ : TanglingFamily) (U : Finset V)
    (n m : Current (Option V)) (A B : Moment V) (τ : LocalTanglings U n m A B) : ℝ≥0∞ :=
  ∏ x : U, ρ _ _ (τ x)

/-- GPPS Theorem 3.12 and Corollary 3.15, pp. 23–24. The unnormalized
integral of a test of a double tangled current. -/
noncomputable def tangledSum {V : Type} [Encodable V] (g lam : ℝ) (ρ : TanglingFamily)
    (U U' : Finset V) (ghost ghost' : Bool) (K : Edge (Option V) → ℝ≥0) (A B : Moment V)
    (F : TangledPair V → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' (n : Current (Option V)) (m : Current (Option V)),
    currentWeight g lam U ghost K A n * currentWeight g lam U' ghost' K B m *
      ∑' τ : LocalTanglings U n m A B, tanglingWeight ρ U n m A B τ * F (labelTanglings U n m A B τ)

/-- GPPS §3.2, pp. 22–23. Ambient vertex labels, with none reserved for the
single collapsed ghost. With erased colours one uses Port itself. -/
abbrev TangledVertex (V P : Type) := Option (V × P)

/-- GPPS §3.2 and Remark 3.8, pp. 22–23. The actual vertices are the listed
moment and bond-copy points in the outer domain, with an optional ghost. -/
def IsGraphVertex {V : Type} (S : Set V) (ghost : Bool) (q : TangledPair V) (A B : Moment V) :
    TangledVertex V (ColouredPort V) → Prop
  | none => ghost = true
  | some (x, (c, .inr i)) => x ∈ S ∧ i < (if c then B x else A x)
  | some (x, (c, .inl (y, i))) =>
      x ∈ S ∧ y.elim (ghost = true) (· ∈ S) ∧ y ≠ some x ∧
        i < (if c then q.1.2 else q.1.1) s(some x, y)

/-- GPPS §3.2, pp. 22–23. An undirected graph on its actual points. -/
structure TangledGraph (V P : Type) where
  vertices : Set (TangledVertex V P)
  graph : SimpleGraph vertices

/-- Read adjacency on ambient labels, requiring both to be vertices. -/
def TangledGraph.adj {V P : Type} (G : TangledGraph V P) (u v : TangledVertex V P) : Prop :=
  ∃ (hu : u ∈ G.vertices) (hv : v ∈ G.vertices), G.graph.Adj ⟨u, hu⟩ ⟨v, hv⟩

/-- GPPS §3.2, pp. 22–23. The graph of paired bond endpoints and local cliques
on the actual coloured points. Symmetrizing the raw relation agrees with
the clique edges of every admissible local partition. -/
def tangledGraph {V : Type} (S : Set V) (ghost : Bool) (q : TangledPair V)
    (A B : Moment V) : TangledGraph V (ColouredPort V) :=
  let mult : Bool → Edge (Option V) → ℕ := fun c => if c then q.1.2 else q.1.1
  let adjacent (u v : TangledVertex V (ColouredPort V)) :=
    match u, v with
    | none, none => False
    | some (x, (c, .inl (none, i))), none
    | none, some (x, (c, .inl (none, i))) => i < mult c s(some x, none)
    | none, some _ | some _, none => False
    | some (x, p), some (y, r) =>
      (x = y ∧ p ≠ r ∧ q.2 x p r = true) ∨
      ∃ (c : Bool) (i : ℕ), x ≠ y ∧ p = (c, .inl (some y, i)) ∧
        r = (c, .inl (some x, i)) ∧ i < mult c s(some x, some y)
  ⟨{v | IsGraphVertex S ghost q A B v},
    SimpleGraph.fromRel (fun u v => adjacent u.val v.val)⟩

/-- GPPS Remark 3.9, p. 23. Forget colour by concatenating the two
numberings per bond and the two numberings of source labels at a site. -/
def eraseColour {V : Type} (n : Edge (Option V) → ℕ) (A : Moment V) :
    TangledVertex V (ColouredPort V) → TangledVertex V (Port V) :=
  Option.map fun (x, c, p) => (x,
    match p with
    | .inl (y, i) => .inl (y, (if c then n s(some x, y) else 0) + i)
    | .inr i => .inr ((if c then A x else 0) + i))

/-- GPPS §3.2 and Remark 3.9, pp. 22–23. A representative of the graph
whose external labels are forgotten. Tests must be invariant under
permutations of external labels within a block. -/
def uncolouredGraph {V : Type} (S : Set V) (ghost : Bool) (q : TangledPair V)
    (A B : Moment V) : TangledGraph V (Port V) :=
  let G := tangledGraph S ghost q A B
  let erase := eraseColour q.1.1 A
  ⟨erase '' G.vertices, SimpleGraph.fromRel fun u v =>
    ∃ a b, G.adj a b ∧ erase a = u.val ∧ erase b = v.val⟩

/-- GPPS §3.2 and Remark 3.9, p. 23. Tests on graphs with unlabelled external
points are functions invariant under relabelling that fixes sites and
all numbered internal points, including the ghost. -/
def IsGraphTest {V : Type} (F : TangledGraph V (Port V) → ℝ≥0∞) : Prop :=
  ∀ G H (e : G.vertices ≃ H.vertices),
    (∀ u, (e u).val.map Prod.fst = u.val.map Prod.fst) →
    (∀ u (x : V) (i : ℕ),
      (e u).val = some (x, .inr i) ↔ u.val = some (x, .inr i)) →
    (∀ u v, G.graph.Adj u v ↔ H.graph.Adj (e u) (e v)) → F G = F H

/-- GPPS Definition 3.10, p. 23. Each component in the smaller induced
graph meets an even number of the second moment's labels. The last B_x
indices carry that moment. When the smaller volume includes a ghost,
its single mark is present exactly for odd total ordinary B degree, as
required by the microscopic mark set T in (3.6), even when both moments
mark the ghost and their ghost parities cancel. -/
def TangledPairing {V : Type} (U' : Finset V) (ghost' : Bool) (A B : Moment V)
    (G : TangledVertex V (Port V) → TangledVertex V (Port V) → Prop) : Prop := by
  classical
  let core := fun v : TangledVertex V (Port V) => v.elim (ghost' = true) (fun u => u.1 ∈ U')
  let marked : Finset (TangledVertex V (Port V)) := (U'.biUnion fun x =>
    ((Finset.range (B x)).image fun i => some (x, Sum.inr (A x + i)))) ∪
      (if ghost' = true ∧ Odd (∑ x ∈ U', B x) then {none} else ∅)
  exact ∀ u ∈ marked, Even (marked.filter (fun v =>
    Relation.ReflTransGen (fun a b => core a ∧ core b ∧ G a b) u v)).card

end Phi44.GPPS

namespace Phi44

open GPPS

/-- GPPS Theorem 3.12, pp. 23–24. The local laws can be taken from one
subsequence of the complete-block laws as in Lemma 3.35. For nested
volumes and nonnegative couplings, moving the second moment to the
first current inserts the pairing event on the smaller induced graph.
The ghost may be absent from both volumes, present only in the outer
volume, or present in both. Source counts off the smaller volume vanish
in the second moment, and each moment has even total degree if its
volume has no ghost. Tests are bounded nonnegative functions of the
externally unlabelled graph. Both weighted sums are finite, so splitting
a bounded real test into its positive and negative parts gives the
real-valued identity of Theorem 3.12.
Proved in §3.5, pp. 26–40, from (3.6), the limit of lifted weights and
the local partition limits. The same identity is asserted for every
family with a common block subsequence. -/
def GPPSTangledSwitching.Stmt : Prop := by
  classical
  exact ∀ g : ℝ, 0 < g → ∀ lam : ℝ,
    IsProbabilityMeasure (singleLaw g lam) ∧
    (∀ p : ℕ, Integrable (fun s => s ^ p) (singleLaw g lam)) ∧
    (∃ ρ : TanglingFamily, IsTanglingLimit g lam ρ) ∧
    ∀ ρ : TanglingFamily, IsTanglingLimit g lam ρ →
      ∀ (V : Type) [Encodable V], ∀ (U U' : Finset V), U' ⊆ U →
        ∀ (ghost ghost' : Bool) (K : Edge (Option V) → ℝ≥0) (A B : Moment V),
          (ghost' = true → ghost = true) → (ghost = false → Even (∑ x ∈ U, A x)) →
          (∀ x ∉ U', B x = 0) → (ghost' = false → Even (∑ x ∈ U', B x)) →
          ∀ F : TangledGraph V (Port V) → ℝ≥0∞,
            IsGraphTest F → (∃ C : ℝ≥0, ∀ G, F G ≤ C) →
            let left := tangledSum g lam ρ U U' ghost ghost' K A B
              (fun q => F (uncolouredGraph U ghost q A B))
            let right := tangledSum g lam ρ U U' ghost ghost' K (A + B) 0 (fun q =>
              let G := uncolouredGraph U ghost q (A + B) 0
              if TangledPairing U' ghost' A B G.adj then F G else 0)
            left < ⊤ ∧ right < ⊤ ∧ left = right

/-- GPPS Proposition 4.1, p. 40, proved in §4.4, pp. 44–45 using
Proposition 4.3 and Lemmas 4.6–4.7. For fixed quartic parameters and
a uniform bound on the number of labels, each admissible partition
has uniformly positive mass for every block subsequential limit.
Bounding total labels is equivalent to bounding the degrees and
source counts up to a fixed factor. -/
def GPPSPositivityOfTanglings.Stmt : Prop :=
  ∀ g : ℝ, 0 < g → ∀ (lam : ℝ) (M : ℕ), ∃ κ : ℝ≥0, 0 < κ ∧
    ∀ ρ : TanglingFamily, IsTanglingLimit g lam ρ → ∀ s t : ℕ,
      Even s → Even t → s + t ≤ M → ∀ p : LocalTangling s t,
      IsAdmissible p → (κ : ℝ≥0∞) ≤ ρ s t p

end Phi44
