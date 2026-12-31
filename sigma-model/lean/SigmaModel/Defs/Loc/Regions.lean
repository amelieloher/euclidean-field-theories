module

public import SigmaModel.Defs.Loc.Geometry

/-! x.s89.regions, e.loc.ratio, u.s89.partition and u.s89.switching (L2878-L2967). -/

@[expose] public section

namespace SigmaModel

variable {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ} (T : Periods G)

open Classical in
/-- Initial marks use the strict threshold of L2878. -/
noncomputable def locMarks (q : Config G n) (ε u : ℝ) : Finset (EdgeOf G) :=
  Finset.univ.filter fun e => ε * u / 2 < ‖T.diff q e‖

open Classical in
/-- Marked bonds link when balls of radius `m` at their endpoints lie within `3m` (L2880). -/
def locMarkLink (m : ℕ) (e f : EdgeOf G) : Prop :=
  ∃ x ∈ ({e.1, T.tip e} : Finset G), ∃ y ∈ ({f.1, T.tip f} : Finset G),
    T.graphDist x y ≤ 5 * m

open Classical in
/-- The component of one marked bond in the link graph. -/
noncomputable def locMarkComponent (I : Finset (EdgeOf G)) (m : ℕ) (e : EdgeOf G) :
    Finset (EdgeOf G) :=
  I.filter fun f => e ∈ I ∧ Relation.ReflTransGen
    (fun a b => a ∈ I ∧ b ∈ I ∧ locMarkLink T m a b) e f

open Classical in
/-- Component regions are unions of the endpoint balls, before adding connecting paths. -/
noncomputable def locRegions (I : Finset (EdgeOf G)) (m : ℕ) : Finset (Finset G) :=
  I.image fun e => Finset.univ.filter fun x =>
    ∃ f ∈ locMarkComponent T I m e, min (T.graphDist x f.1) (T.graphDist x (T.tip f)) ≤ m

open Classical in
/-- Marks originally supported by a region. -/
noncomputable def locMarksIn (I : Finset (EdgeOf G)) (A : Finset G) : Finset (EdgeOf G) :=
  I.filter fun e => e.1 ∈ A ∨ T.tip e ∈ A

open Classical in
/-- Change every region on `remove` using the original boundary data.
The results for different orders agree when the regions are disjoint. -/
noncomputable def locFillOutside (fill : Finset G → Config G n → Config G n)
    (remove : List (Finset G)) (q : Config G n) : Config G n :=
  remove.foldl (fun q' A x => if x ∈ A then fill A q x else q' x) q

open Classical in
/-- `Z(S)` is the signed cover on the field filled outside its retained set `S` (L2884). -/
noncomputable def locRegionCover (K : WeightFamily ℝ n G) (u : ℝ) (A : Finset (Finset G))
    (fill : Finset G → Config G n → Config G n) (q : Config G n) (S : Finset (Finset G)) : ℝ :=
  T.coverSum K u (locFillOutside fill (A \ S).toList q)

open Classical in
/-- Partitions of a finite set into nonempty parts (L2908). -/
noncomputable def locPartitions {A : Type} [Fintype A] (S : Finset A) :
    Finset (Finset (Finset A)) :=
  (Finset.univ : Finset (Finset (Finset A))).filter fun π =>
    (∀ U ∈ π, U.Nonempty) ∧ (π : Set (Finset A)).PairwiseDisjoint id ∧ π.biUnion id = S

/-- Partition expansion with a single connected coefficient for every nonempty retained set. -/
noncomputable def locPartitionSum {A : Type} [Fintype A]
    (C : Finset A → ℝ) (S : Finset A) : ℝ :=
  ∑ π ∈ locPartitions S, ∏ U ∈ π, C U

open Classical in
/-- Partitions of `S` and `S.erase a` whose incidence graph is the one component through `a`
(L2943-L2947). Opposite copies are linked by any common element of two parts. -/
noncomputable def locSwitchComponents {A : Type} [Fintype A] (S : Finset A) (a : A) :
    Finset (Finset (Finset A) × Finset (Finset A)) :=
  Finset.univ.filter fun π =>
    let U := π.1.biUnion id
    let vertices := (π.1.image fun u => (true, u)) ∪ (π.2.image fun u => (false, u))
    a ∈ U ∧ U ⊆ S ∧ π.1 ∈ locPartitions U ∧ π.2 ∈ locPartitions (U.erase a) ∧
    ∀ p ∈ vertices, ∀ q ∈ vertices, Relation.ReflTransGen
      (fun c d => c ∈ vertices ∧ d ∈ vertices ∧ c.1 ≠ d.1 ∧ (c.2 ∩ d.2).Nonempty)
      p q

open Classical in
/-- Sparsity on connected sets rooted at a site (L2976-L2990). -/
def locSparseAt (I : Finset (EdgeOf G)) (b P : ℝ) (l : ℕ) (x : G) : Prop :=
  ∀ E : Finset G, T.Connected E → x ∈ E → l ≤ E.card →
    ((locMarksIn T I E).card : ℝ) ≤ b ^ (-P) * E.card

/-- Costs `D a` indexed by the regions, each carried by one connected set through the points
`pts` and through a mark of the region (L2960-L2966). `h` is the total load, `k` the number of
counted marks, `rate` the factor of the load. -/
def LocFootprint {G : Type} [AddCommGroup G] (T : Periods G) (I : Finset (EdgeOf G))
    (A : Finset (Finset G)) (M : ℕ) (b E C rate : ℝ) (pts : Finset G) (D : Finset G → ℝ) : Prop :=
  (∀ a, 0 ≤ D a) ∧ ∀ a ∈ A, D a ≠ 0 → ∃ (Q : Finset G) (h k : ℕ),
    T.Connected Q ∧ pts ⊆ Q ∧ (∃ e ∈ I, e.1 ∈ a ∧ e.1 ∈ Q ∧ T.tip e ∈ Q) ∧
    k ≤ 2 * (locMarksIn T I Q).card ∧
    (Q.card : ℝ) ≤ C * ((M : ℝ) ^ 2 * h + b ^ 4 * k) ∧
    D a ≤ C * Real.exp (-rate * h + C * b ^ (E + 4) * k)

end SigmaModel

