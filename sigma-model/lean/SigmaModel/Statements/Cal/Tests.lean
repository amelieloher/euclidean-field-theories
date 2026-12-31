module

public import SigmaModel.Statements.Cal.Scalar
public import SigmaModel.Statements.Cal.Posterior
public import SigmaModel.Statements.Entropy.Harmonic

/-!
# c.cal.trace, c.cal.tests, P2:L5127–5190
Monomials and polynomials are evaluated in the ambient Euclidean variables.
Deterministic windows are projected through the actual parent map.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

namespace SigmaModel

open Compact Stiff Cal

noncomputable section

def Cal.monomialValue {n : ℕ} (a : Fin n →₀ ℕ) (z : Amb n) : ℝ :=
  ∏ h : Fin n, z h ^ a h

def Cal.monomialDegree {n : ℕ} (a : Fin n →₀ ℕ) : ℕ := ∑ h : Fin n, a h

/-- Trace removal at separated sites. The polynomial is selected from the
first monomial and first site before the other sites and the starting law.
P2:L5130–5157. Starts are at reverse depth zero as in P2:L4825.
The separation premise for a single site is empty. -/
def CalTrace.Stmt : Prop :=
  ForLargeRules fun r =>
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ H ≥ H₀, ∀ a₀ : ℕ, 2 ≤ a₀ →
    ∀ M : ℝ, 0 < M →
    ∃ C A₀ : ℝ, 0 < C ∧ 0 < A₀ ∧ ∃ j₀ : ℕ,
    ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), s.H = H →
    ∀ E : Reference D true, E.Valid r →
    ∀ i : Fin (s.J+1), j₀ ≤ depth i →
    ∀ (x : s.LevelSite true i) (a : Fin s.n →₀ ℕ), monomialDegree a ≤ a₀-2 →
    ∃ P : MvPolynomial (Fin s.n) ℝ,
      P.totalDegree ≤ monomialDegree a ∧ rotorCoeffNorm P ≤ C ∧
      ∀ t : ℕ, t+1 ≤ a₀ →
      ∀ (xs : Fin (t+1) → s.LevelSite true i) (α : Fin (t+1) → Fin s.n →₀ ℕ),
        xs 0 = x → α 0 = a →
        (∑ h, monomialDegree (α h)) ≤ a₀-2 →
        (∀ h k : Fin (t+1), h ≠ k → (D.b i.val)^A₀ ≤ siteDist (xs h) (xs k)) →
      ∀ ν : Measure (Level s true (Fin.last s.J)),
        Supported ν (levelSupport D r.t true (Fin.last s.J)) →
      let f := fun z : Run s true =>
        let u := z.U D i x
        (‖u‖^2 * monomialValue a u - MvPolynomial.eval (fun k => u k) P) *
          ∏ h ∈ (Finset.univ.erase (0 : Fin (t+1))),
            monomialValue (α h) (z.U D i (xs h))
      Integrable f (E.fromEnd ν) ∧ |∫ z, f z ∂E.fromEnd ν| ≤ C * (D.b i.val)^(-M)

/-- Pointwise posterior of the microscopic average, after undoing the
independent appended cutoff. Averaging single-site estimates avoids a
constant growing with the number of descendants. P2:L5160–5164,L5175–5179. -/
def CalTestsLocal.Stmt : Prop :=
  ForLargeRules fun r =>
    ∃ C c : ℝ, ∃ P : ℕ, 0 < C ∧ 0 < c ∧ ∃ H₀ : ℝ, 1 ≤ H₀ ∧
    ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), H₀ ≤ s.H →
    ∀ E : Reference D true, E.Valid r →
    ∀ i j : Fin (s.J+1), i ≤ j → letI := s.levelNeZero hs true i
    ∀ x : s.LevelSite true j,
      Measurable (fun V => E.Y i j V x) ∧
      (∀ V ∈ outputSupport s true i r.a₂ r.cut,
        ‖E.Y i j V x‖ ≤ C * (D.b i.val)^spinNu s.n 1) ∧
      ∀ V V', V ∈ outputSupport s true i r.a₂ r.cut →
        V' ∈ outputSupport s true i r.a₂ r.cut →
      ∀ radius : ℕ,
        Set.EqOn V V' (Compact.neighbourhood (descendants s hs true i j {x}) radius) →
        ‖E.Y i j V x - E.Y i j V' x‖ ≤ C * (D.b i.val)^P * Real.exp (-c*radius)

/-- Y is the indicated pointwise version of the posterior mean.
P2:L5160,L5175–5178. The integral identity is on every measurable output event. -/
def CalTestsPosteriorIdentity.Stmt : Prop :=
  ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs) (r : Rules)
    (E : Reference D true), E.Valid r →
    ∀ i j : Fin (s.J+1), i ≤ j → ∀ x : s.LevelSite true j,
    let M := Run.M E.samplers i
    let Y := fun z : Run s true => E.Y i j (M z) x
    let X := fun z : Run s true => z.X hs j x
    Measurable Y ∧ Integrable Y E.P ∧ Integrable X E.P ∧
    ∀ B : Set (Level s true i), MeasurableSet B →
      (∫ z in M ⁻¹' B, X z ∂E.P) = ∫ z in M ⁻¹' B, Y z ∂E.P

def Cal.windowAtEnd {s : Schedule} {ref : Bool} {t : ℕ}
    (levels : Fin t → Fin (s.J+1)) (sites : ∀ h, s.LevelSite ref (levels h)) :
    Finset (s.LevelSite ref (Fin.last s.J)) :=
  Finset.univ.image fun h => ancestor s ref (levels h) (Fin.last s.J) (sites h)

def Cal.WindowBounds {s : Schedule} (_hs : s.Valid) (ref : Bool) {m t : ℕ}
    (levels : Fin t → Fin (s.J+1)) (sites : Fin m → ∀ h, s.LevelSite ref (levels h))
    (diam mult : ℕ) : Prop :=
  (∀ z, Hist.setDiameter (windowAtEnd levels (sites z)) ≤ diam) ∧
    ∀ y : s.LevelSite ref (Fin.last s.J),
      (Finset.univ.filter fun z => y ∈ windowAtEnd levels (sites z)).card ≤ mult

/-- The two limits in P2:L5166–5172 as uniform thresholds.
k is fixed before the size, temperature and entropy thresholds. The
test and projected window bounds are fixed before k. -/
def CalTestsLimit.Stmt : Prop :=
  ForLargeRules fun r =>
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ H ≥ H₀, ∀ t : ℕ,
    ∀ (j : Fin t → ℕ) (f : MvPolynomial (Fin t × Fin r.n) ℝ) (diam mult : ℕ),
    ∀ ε : ℝ, 0 < ε → ∃ k₀ : ℕ,
      (∀ h, j h ≤ k₀) ∧ ∀ k ≥ k₀,
      ∃ (m₀ : ℕ) (β₀ δ : ℝ), 0 < m₀ ∧ H ≤ β₀ ∧ 0 < δ ∧
      ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), s.H = H →
      β₀ ≤ s.β → ∀ hn : s.n = r.n, ∀ E : Reference D true, E.Valid r →
      ∀ (i : Fin (s.J+1)), depth i = k →
      ∀ (levels : Fin t → Fin (s.J+1)), (∀ h, depth (levels h) = j h) →
      ∀ m ≥ m₀, ∀ sites : Fin m → ∀ h, s.LevelSite true (levels h),
        WindowBounds hs true levels sites diam mult →
      ∀ T : Measure (Run s true), IsProbabilityMeasure T → T ≪ E.P →
        klDiv T E.P ≤ ENNReal.ofReal (δ * m) →
      (∑ z : Fin m, |(∫ w, MvPolynomial.eval (fun h =>
        E.Y i (levels h.1) (w.M E.samplers i) (sites z h.1) (Fin.cast hn.symm h.2)) f ∂T) -
        ∫ w, MvPolynomial.eval (fun h =>
          w.X hs (levels h.1) (sites z h.1) (Fin.cast hn.symm h.2)) f ∂E.T0 T|) / m ≤ ε

end
end SigmaModel
