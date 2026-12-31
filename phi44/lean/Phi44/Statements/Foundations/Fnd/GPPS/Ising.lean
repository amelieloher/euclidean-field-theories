module

public import Phi44.Statements.Foundations.Fnd.GPPS.Currents
public import Mathlib.Data.Finset.SymmDiff

/-! # The finite Ising switching identity and the Griffiths–Simon block -/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology symmDiff

namespace Phi44.GPPS

/-- GPPS Lemma 3.30, p. 30. The Ising source condition, including every vertex
of the graph. The microscopic ghost can be included as an ordinary vertex
of this parity calculation. -/
def IsingSources {V : Type} (S : Finset V) (n : Current V) : Prop :=
  ∀ x, Odd (degree n x) ↔ x ∈ S

/-- GPPS Lemma 3.30, p. 30. The Ising bond weight in an induced subgraph at
fixed sources. -/
noncomputable def isingWeight {V : Type} (U S : Finset V) (K : Edge V → ℝ≥0)
    (n : Current V) : ℝ≥0∞ := by
  classical
  exact if IsingSources S n then
    bondWeight (fun e => if ∀ x ∈ e, x ∈ U then K e else 0) n
  else 0

/-- GPPS Lemma 3.30, p. 30. Connectivity using the edges of a current induced
on a chosen smaller volume. -/
def IsingConnected {V : Type} (U : Finset V) (n : Current V) (x y : V) : Prop :=
  Relation.ReflTransGen (fun u v => u ∈ U ∧ v ∈ U ∧ u ≠ v ∧ 0 < n s(u, v)) x y

/-- GPPS Lemma 3.30, p. 30. Every cluster of the induced current contains an
even number of marked vertices. It suffices to check clusters that meet T. -/
noncomputable def IsingPairing {V : Type} (U T : Finset V) (n : Current V) : Prop := by
  classical
  exact ∀ x ∈ T, Even (T.filter (IsingConnected U n x)).card

/-- GPPS (3.4), p. 26. The scale of one spin of the Griffiths–Simon block.
The quartic parameter in GPPS is g/4. -/
noncomputable def spinScale (g : ℝ) (N : ℕ) : ℝ :=
  (3 * g) ^ (-(1 / 4) : ℝ) * (N : ℝ) ^ (-(3 / 4) : ℝ)

/-- GPPS (3.4), p. 26. The exchange coupling of one unordered pair in the
Curie–Weiss block. It is positive for all sufficiently large N. -/
noncomputable def blockExchange (g lam : ℝ) (N : ℕ) : ℝ :=
  (1 - (8 + lam) / ((3 * g) ^ (1 / 2 : ℝ) * Real.sqrt N)) / N

/-- GPPS §3.5.2, pp. 28–29. Nonnegative prelimit coupling on one complete block.
Clipping affects only the finitely many N outside the ferromagnetic range. -/
noncomputable def blockCoupling (g lam : ℝ) (N : ℕ) : Edge (Fin N) → ℝ≥0 := by
  classical
  exact fun e => if e.IsDiag then 0 else Real.toNNReal (blockExchange g lam N)

/-- GPPS Definition 3.33, pp. 31–32. The internal current partition sum of a
complete block at prescribed microscopic sources. -/
noncomputable def blockMass (g lam : ℝ) (N : ℕ) (S : Finset (Fin N)) : ℝ≥0∞ :=
  ∑' n, isingWeight Finset.univ S (blockCoupling g lam N) n

/-- GPPS Definition 3.33, p. 31. Consecutive distinct vertices in a complete block,
with the natural zero-based indexing of Fin. -/
def blockMarks (N offset count : ℕ) : Finset (Fin N) :=
  Finset.univ.filter fun i => offset ≤ i.val ∧ i.val < offset + count

/-- GPPS §3.5.2, pp. 28–29. View a microscopic vertex in its macroscopic block. -/
def blockSite {V : Type} {N : ℕ} : Option (V × Fin N) → Option V :=
  Option.map Prod.fst

/-- GPPS §3.5.1–2, pp. 26–29. One complete Ising block per site, exchange
c_N² K between blocks and c_N K to the common ghost. Unordered distinct
pairs have exchange d_N inside a block, as in the current product. -/
noncomputable def microCoupling {V : Type} (g lam : ℝ) (N : ℕ) (K : Edge (Option V) → ℝ≥0) :
    Edge (Option (V × Fin N)) → ℝ≥0 := by
  classical
  exact fun e =>
    let e' := e.map blockSite
    if e.IsDiag then 0
    else if e'.IsDiag then Real.toNNReal (blockExchange g lam N)
    else Real.toNNReal (spinScale g N) ^ (if none ∈ e' then 1 else 2) * K e'

/-- GPPS §3.5.1, p. 26. A finite set of complete microscopic blocks. -/
noncomputable def microVolume {V : Type} (U : Finset V) (N : ℕ) : Finset (V × Fin N) :=
  U ×ˢ Finset.univ

/-- GPPS §3.5.2, p. 28. The microscopic sources at ordinary vertices
are the first A_x points of block x; parity fixes the ghost source. -/
def IsLiftSource {V : Type} {N : ℕ} (U : Finset V) (A : Moment V)
    (m : Current (Option (V × Fin N))) : Prop :=
  ∀ x i, Odd (degree m (some (x, i))) ↔ x ∈ U ∧ i.val < A x

/-- GPPS §3.5.2, pp. 28–29. Equality to the projected current Θ_N, obtained by
summing only inter-block edges and edges to the ghost. -/
def ProjectsTo {V : Type} {N : ℕ} (m : Current (Option (V × Fin N)))
    (n : Current (Option V)) : Prop := by
  classical
  exact ∀ e, n e = m.sum (fun f k => if ¬ e.IsDiag ∧ f.map blockSite = e then k else 0)

/-- GPPS Definition 3.27, p. 29. No external bond meets a marked microscopic
vertex and each ordinary microscopic vertex has at most one external endpoint. -/
def IsGoodLift {V : Type} {N : ℕ} (m : Current (Option (V × Fin N))) : Prop := by
  classical
  exact ∀ (x : V) (i : Fin N),
    let ext := m.sum fun e k => if some (x, i) ∈ e ∧ ¬ (e.map blockSite).IsDiag then k else 0
    ext ≤ 1 ∧ (Odd (degree m (some (x, i))) → ext = 0)

/-- GPPS Proposition 3.28 and (3.5), p. 29. The two renormalized lift sums,
chosen by whether the lift satisfies Definition 3.27. -/
noncomputable def liftMass {V : Type} (g lam : ℝ) (U : Finset V) (ghost : Bool)
    (K : Edge (Option V) → ℝ≥0) (A : Moment V) (n : Current (Option V))
    (good : Bool) (N : ℕ) : ℝ≥0∞ := by
  classical
  exact ENNReal.ofReal (spinScale g N * N) ^ (∑ x ∈ U, A x) /
      blockMass g lam N ∅ ^ U.card *
    ∑' m : Current (Option (V × Fin N)),
      if IsLiftSource U A m ∧ ProjectsTo m n ∧ (IsGoodLift m ↔ good = true) then
        bondWeight (cutCoupling (microCoupling g lam N K) (microVolume U N) ghost) m
      else 0

end Phi44.GPPS

namespace Phi44

open GPPS

/-- GPPS Lemma 3.30, p. 30, equation (3.6), the standard finite Ising
switching lemma (Aizenman, Lemma 3.2, cited on p. 5). For nested volumes
and nonnegative couplings the source allocation can be switched, with
the pairing event in the smaller induced graph. The identity is written
with bounded nonnegative tests, so there is no conditional normalization. -/
def GPPSIsingSwitching.Stmt : Prop := by
  classical
  exact ∀ (V : Type) (U U' S T : Finset V), U' ⊆ U → S ⊆ U → T ⊆ U' →
    ∀ (K : Edge V → ℝ≥0) (F : Current V → ℝ≥0∞), (∃ C : ℝ≥0, ∀ n, F n ≤ C) →
      (∑' (n : Current V) (m : Current V),
        isingWeight U S K n * isingWeight U' T K m * F (n + m)) =
      (∑' (n : Current V) (m : Current V),
        isingWeight U (S ∆ T) K n * isingWeight U' ∅ K m *
          (if IsingPairing U' T (n + m) then F (n + m) else 0))

/-- GPPS Lemma 3.26, pp. 27–28, from the Griffiths–Simon approximation
[GS73], Proposition 3.24, and the estimate for repeated indices.
For fixed p and positive quartic coefficient, the rescaled Ising monomial
on p distinct vertices tends to the one-spin moment. The monomial is
written as the ratio of Ising current sums. D8 asserts the eventual
positive finite denominator and integrability of the limiting moment. -/
def GPPSBlockMoments.Stmt : Prop :=
  ∀ g : ℝ, 0 < g → ∀ (lam : ℝ) (p : ℕ),
    IsProbabilityMeasure (singleLaw g lam) ∧ Integrable (fun s => s ^ p) (singleLaw g lam) ∧
    (∀ᶠ N in atTop, p ≤ N ∧ 0 < blockExchange g lam N ∧
      0 < blockMass g lam N ∅ ∧ blockMass g lam N ∅ < ⊤ ∧
      blockMass g lam N (blockMarks N 0 p) < ⊤) ∧
    Tendsto (fun N => (spinScale g N * N) ^ p *
      (blockMass g lam N (blockMarks N 0 p) / blockMass g lam N ∅).toReal)
      atTop (𝓝 (singleMoment g lam p))

/-- GPPS Proposition 3.28, p. 29, equations (3.5), proved in §3.5.3
(pp. 37–40), with the ghost estimates in Remark 3.46. At any fixed
current with the prescribed sources, weights of good microscopic lifts
converge to (3.2) and the complementary weights vanish. The finite
parameters are identical on both sides. The denominator is positive and
finite eventually, the single-site moments exist, and both sums at those
N are finite. -/
def GPPSLiftWeights.Stmt : Prop :=
  ∀ g : ℝ, 0 < g → ∀ (lam : ℝ) (V : Type) (U : Finset V) (ghost : Bool)
    (K : Edge (Option V) → ℝ≥0) (A : Moment V) (n : Current (Option V)),
    IsProbabilityMeasure (singleLaw g lam) ∧ (∀ p : ℕ, Integrable (fun s => s ^ p) (singleLaw g lam)) ∧
    (∀ᶠ N in atTop, 0 < blockExchange g lam N ∧
      0 < blockMass g lam N ∅ ∧ blockMass g lam N ∅ < ⊤ ∧
      liftMass g lam U ghost K A n true N < ⊤ ∧ liftMass g lam U ghost K A n false N < ⊤) ∧
    Tendsto (liftMass g lam U ghost K A n true) atTop (𝓝 (currentWeight g lam U ghost K A n)) ∧
    Tendsto (liftMass g lam U ghost K A n false) atTop (𝓝 0)

end Phi44
