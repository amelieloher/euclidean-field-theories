module

public import Phi44.Statements.Foundations.Fnd.GPPS.Tanglings
public import Mathlib.Order.Filter.Cofinite

/-! # The mixed plus/free current in infinite volume -/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace Phi44.GPPS

/-- GPPS Definition 5.6, p. 49. The finite mixed sourceless probability
law, extended by zero to the lattice. The first current sees the
positive exterior through the ghost and the second sees the zero exterior. -/
noncomputable def mixedLaw (g lam : ℝ) (ρ : TanglingFamily) (r : ℕ) :
    Measure (TangledPair Site) :=
  let U := box r
  let K := latticeCoupling U (plusBoundary r)
  (currentMass g lam U true K 0 * currentMass g lam U false K 0)⁻¹ •
    Measure.sum (fun n : Current (Option Site) =>
      Measure.sum (fun m : Current (Option Site) =>
        Measure.sum (fun τ : LocalTanglings U n m 0 0 =>
          (currentWeight g lam U true K 0 n * currentWeight g lam U false K 0 m *
            tanglingWeight ρ U n m 0 0 τ) • Measure.dirac (labelTanglings U n m 0 0 τ))))

/-- GPPS Proposition 5.7, pp. 49–50. A cylinder event is determined by finitely
many edge counts and finitely many block tanglings. Measurability is imposed
separately, using the product measurable structure. -/
def IsCurrentCylinder (E : Set (TangledPair Site)) : Prop :=
  ∃ (F : Finset (Edge (Option Site))) (S : Finset Site), ∀ p q : TangledPair Site,
    (∀ e ∈ F, p.1.1 e = q.1.1 e ∧ p.1.2 e = q.1.2 e) →
    (∀ x ∈ S, p.2 x = q.2 x) → (p ∈ E ↔ q ∈ E)

/-- GPPS Proposition 5.7, pp. 49–50. The limit law is specified by its cylinder
limits. The two finite normalizing sums are positive and finite. -/
def IsMixedCurrentLimit (g lam : ℝ) (ρ : TanglingFamily) (P : Measure (TangledPair Site)) : Prop :=
  IsProbabilityMeasure P ∧
  (∀ r, let U := box r; let K := latticeCoupling U (plusBoundary r)
    0 < currentMass g lam U true K 0 ∧ currentMass g lam U true K 0 < ⊤ ∧
    0 < currentMass g lam U false K 0 ∧ currentMass g lam U false K 0 < ⊤ ∧
    IsProbabilityMeasure (mixedLaw g lam ρ r)) ∧
  ∀ E : Set (TangledPair Site), MeasurableSet E → IsCurrentCylinder E →
    Tendsto (fun r => mixedLaw g lam ρ r E) atTop (𝓝 (P E))

/-- GPPS Proposition 5.7, p. 50. Pull a local label back from a translated
block, keeping its bond-copy index or source index unchanged. -/
def shiftPort (a : Site) : ColouredPort Site → ColouredPort Site :=
  fun (c, p) => (c, p.elim (fun (y, i) => .inl (y.map (· + a), i)) Sum.inr)

/-- GPPS Proposition 5.7, p. 50. Translation of a pair of currents and
its block partitions, specialized to lattice translations. -/
def shiftTangled (a : Site) (q : TangledPair Site) : TangledPair Site :=
  let move := Sym2.map (Option.map (· + a))
  ((fun e => q.1.1 (move e), fun e => q.1.2 (move e)),
    fun x p r => q.2 (x + a) (shiftPort a p) (shiftPort a r))

/-- GPPS Proposition 5.7, p. 50. Translation invariance and mixing on
measurable events, with the cofinite filter on sites. -/
def IsTangledMixing (P : Measure (TangledPair Site)) : Prop :=
  (∀ a, Measurable (shiftTangled a) ∧ P.map (shiftTangled a) = P) ∧
  ∀ E F : Set (TangledPair Site), MeasurableSet E → MeasurableSet F →
    Tendsto (fun a : Site => P (E ∩ shiftTangled a ⁻¹' F)) cofinite (𝓝 (P E * P F))

/-- GPPS Remark 5.5, p. 48. In infinite volume only ordinary
nearest-neighbour lattice bonds carry positive current. -/
def HasLatticeSupport (q : TangledPair Site) : Prop :=
  ∀ e, q.1.1 e ≠ 0 ∨ q.1.2 e ≠ 0 →
    ∃ (x : Site) (k : Fin 4), e = s(some x, some (x + unitVec k))

/-- GPPS §§3.2 and 5.2, pp. 22 and 49. A label exists in a sourceless block
exactly when it represents a copy of an incident bond. -/
def IsActivePort (q : TangledPair Site) (x : Site) (p : ColouredPort Site) : Prop :=
  IsGraphVertex Set.univ false q 0 0 (some (x, p))

/-- GPPS Proposition 5.7, p. 50. Local tangling edges in the limit join
only existing labels of the sourceless blocks. -/
def HasActiveTanglings (q : TangledPair Site) : Prop :=
  ∀ x p r, q.2 x p r = true → IsActivePort q x p ∧ IsActivePort q x r

/-- GPPS §3.2 and Proposition 5.7, pp. 22 and 49–50. The relation restricted
to the active labels of each block partitions them into classes with
finitely many points of each colour and with both counts even. -/
def HasAdmissibleBlocks (q : TangledPair Site) : Prop :=
  ∀ x : Site,
    let R := fun p r : {p // IsActivePort q x p} => q.2 x p.val r.val = true
    Equivalence R ∧
      ∀ p : {p // IsActivePort q x p}, ∀ c : Bool,
        let members := {r : ColouredPort Site |
          IsActivePort q x r ∧ r.1 = c ∧ q.2 x p.val r = true}
        ∃ s : Finset (ColouredPort Site), (↑s : Set (ColouredPort Site)) = members ∧ Even s.card

/-- GPPS §5.1, p. 48. Each sourceless current retains even degree at every
ordinary site. On lattice support only the eight incident bonds count. -/
def HasEvenLatticeDegrees (q : TangledPair Site) : Prop :=
  ∀ (x : Site) (c : Bool),
    let n := if c then q.1.2 else q.1.1
    Even (∑ k : Fin 4, (n s(some x, some (x + unitVec k)) + n s(some x, some (x - unitVec k))))

/-- GPPS Lemma 5.3, p. 46. The total endpoint count of the two infinite
currents at one site, on the lattice support of the limit. -/
def latticeDegree (q : TangledPair Site) (x : Site) : ℕ :=
  ∑ k : Fin 4, (let e := s(some x, some (x + unitVec k))
    let f := s(some x, some (x - unitVec k))
    q.1.1 e + q.1.2 e + q.1.1 f + q.1.2 f)

/-- GPPS §3.2, p. 22, and §5.3, p. 50. Connectivity in the subgraph induced
by the labels in W, retaining only actual vertices of the sourceless
ghost-free graph. -/
def CurrentConnectedIn (W : Set (TangledVertex Site (ColouredPort Site))) (q : TangledPair Site)
    (u v : TangledVertex Site (ColouredPort Site)) : Prop :=
  let G := tangledGraph Set.univ false q 0 0
  u ∈ G.vertices ∧ v ∈ G.vertices ∧ u ∈ W ∧ v ∈ W ∧
    Relation.ReflTransGen (fun a b => a ∈ W ∧ b ∈ W ∧ G.adj a b) u v

/-- GPPS §5.3 and Definition 6.4, pp. 50 and 54–55. Cluster membership
in the graph of actual labelled points, including local tangling edges. -/
def CurrentConnected (q : TangledPair Site) (u v : TangledVertex Site (ColouredPort Site)) : Prop :=
  CurrentConnectedIn Set.univ q u v

/-- GPPS Proposition 5.12, p. 51. A labelled vertex is in an infinite cluster
if its cluster contains infinitely many labelled vertices. On lattice
support a finite set of sites has only finitely many active labels. -/
def InInfiniteCluster (q : TangledPair Site) (u : TangledVertex Site (ColouredPort Site)) : Prop :=
  Set.Infinite {v | CurrentConnected q u v}

/-- GPPS Proposition 5.12, p. 51. All vertices in infinite clusters belong
to the same cluster. -/
def AtMostOneInfiniteCluster (q : TangledPair Site) : Prop :=
  ∀ u v, InInfiniteCluster q u → InInfiniteCluster q v → CurrentConnected q u v

/-- GPPS Lemma 6.6, p. 55. The event that the block of x meets an
infinite cluster. -/
def ReachesInfinity (x : Site) : Set (TangledPair Site) :=
  {q | ∃ p : ColouredPort Site, InInfiniteCluster q (some (x, p))}

/-- GPPS §5.2–3 and Lemma 6.6, pp. 49–51 and 55. The connectivity tests
and local degree used by the mixed-current comparison are measurable
on the raw product space. W permits localized path tests. -/
def current_events_measurable : Prop :=
  (∀ W u v, MeasurableSet {q | CurrentConnectedIn W q u v}) ∧
  (∀ u, MeasurableSet {q | InInfiniteCluster q u}) ∧
  (∀ x, MeasurableSet (ReachesInfinity x)) ∧
  MeasurableSet {q | AtMostOneInfiniteCluster q} ∧
  ∀ x, Measurable fun q => (latticeDegree q x : ℝ≥0∞)

end Phi44.GPPS

namespace Phi44

open GPPS

/-- GPPS Proposition 5.7, pp. 49–50, mixed plus/free part. For positive
quartic coefficient, at every mass and for every simultaneous local block
limit, the mixed sourceless laws have a limit on cylinder events and it is
translation invariant and mixing. Its currents have lattice support
(Remark 5.5), even degrees and admissible local partitions almost surely,
and finite expected local degree (Lemma 5.3). The cluster events and the
degree integrand are measurable on raw coordinates. The plus spin
limit used in Proposition 5.2 is recorded with the positive
exterior, using phi44.tex lines 2773–2781 in place of GPPS Proposition 2.6. -/
def GPPSMixedCurrentLimit.Stmt : Prop :=
  ∀ g : ℝ, 0 < g → ∀ lam : ℝ,
    (∀ r, IsProbabilityMeasure (specification g lam 0 (box r) (plusBoundary r))) ∧
    (∀ γ : Measure Field, IsLargestTemperedGibbs g lam γ →
      ConvergesLocallyWithMoments (fun r => specification g lam 0 (box r) (plusBoundary r)) γ) ∧
    current_events_measurable ∧
    ∀ ρ : TanglingFamily, IsTanglingLimit g lam ρ →
      (∃ P : Measure (TangledPair Site), IsMixedCurrentLimit g lam ρ P) ∧
      ∀ P : Measure (TangledPair Site), IsMixedCurrentLimit g lam ρ P →
        IsTangledMixing P ∧
          (∀ᵐ q ∂P, HasLatticeSupport q ∧ HasActiveTanglings q ∧
            HasAdmissibleBlocks q ∧ HasEvenLatticeDegrees q) ∧
          ∀ x : Site, (∫⁻ q, (latticeDegree q x : ℝ≥0∞) ∂P) < ⊤

/-- GPPS Proposition 5.12, pp. 51–53, mixed plus/free part. In the limit
there is almost surely at most one infinite cluster. GPPS proves this
by the insertion maps of Propositions 5.9 and 5.11 and the trifurcation
count (5.13)–(5.16). Only nearest-neighbour lattice bonds are needed. -/
def GPPSUniqueInfiniteCluster.Stmt : Prop :=
  ∀ g : ℝ, 0 < g → ∀ (lam : ℝ) (ρ : TanglingFamily), IsTanglingLimit g lam ρ →
    ∀ P : Measure (TangledPair Site), IsMixedCurrentLimit g lam ρ P →
      ∀ᵐ q ∂P, AtMostOneInfiniteCluster q

end Phi44
