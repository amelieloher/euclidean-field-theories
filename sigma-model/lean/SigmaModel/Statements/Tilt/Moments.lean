module

public import SigmaModel.Defs.Tilt.Profile
public import SigmaModel.Statements.Cal.Scalar
public import SigmaModel.Statements.Cal.Reference
public import SigmaModel.Statements.Entropy.Harmonic
public import SigmaModel.Statements.Entropy.Windows

/-!
# p.tilt.moments, u.tilt.positive, u.tilt.trace, P2:L5288–5425
Simultaneous induction over all fixed depths and finite offset sets. The
polynomial and direction families are evaluated only at the fixed dimension
of the rules. Transport is stated with approximate plans, as used at L5622.
-/

@[expose] public section

open MeasureTheory SigmaModel.Tilt SigmaModel.Compact
open scoped ENNReal

namespace SigmaModel

/-- The induction assertion at exactly one homogeneous degree. -/
def Tilt.DegreeMoments (r : Cal.Rules) (H : ℝ) (m : ℕ) : Prop :=
  ∀ (j : ℕ) (A : Finset (Site 0 0)), A.Nonempty →
  ∀ f : (n : ℕ) → MvPolynomial (A × Fin n) ℝ,
    (∀ n, (f n).IsHomogeneous m) →
  ∀ δ : ℝ, 0 < δ →
    UniformTilts r H j fun s hs _ E hj T o h =>
      meanGap E.P (E.T0 T) (square o h)
        (fun x z => MvPolynomial.eval (runProfile hs j hj A x z) (f s.n)) ≤ δ

/-- The positive part estimate (P2:L5335–5379), using only lower-degree
comparison. In the proof fix t, then the appended level and rectangle side,
before taking the joint h,beta limit. The lower moment hypotheses are
simultaneous in the depths including the appended level. -/
def TiltPositive.Stmt : Prop :=
  Tilt.ForLargeRules fun r =>
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ H ≥ H₀, ∀ m : ℕ, 0 < m →
      (∀ k < m, DegreeMoments r H k) →
    ∀ (j : ℕ) (A : Finset (Site 0 0)), A.Nonempty →
    ∀ u : (n : ℕ) → A × Fin n → ℝ, AdmissibleProfile (u r.n) →
    ∀ δ : ℝ, 0 < δ →
      UniformTilts r H j fun s hs _ E hj T o h =>
        positiveGap E.P (E.T0 T) (square o h)
          (fun x z => runTest hs j hj A (u s.n) x z ^ m) ≤ δ

/-- At a large fixed depth and separated offsets, trace reduction supplies
the coefficient bound. Constants precede the depth and offsets; the
separation exponent may depend on the degree and H (P2:L5398–5416).
The trace error is budgeted before the tolerance in the inner limit. -/
def TiltSeparatedTrace.Stmt : Prop :=
  Tilt.ForLargeRules fun r =>
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ H ≥ H₀, ∀ m : ℕ, 0 < m →
      (∀ k < m, DegreeMoments r H k) →
    ∃ (C : ℝ) (A₀ l₀ : ℕ), 0 < C ∧ 0 < A₀ ∧
    ∀ l ≥ l₀, ∀ A : Finset (Site 0 0), A.Nonempty → A.card ≤ m →
      (∀ a ∈ A, ∀ b ∈ A, a ≠ b → (H+l)^A₀ ≤ siteDist a b) →
      ∀ δ : ℝ, 0 < δ →
        UniformTilts r H l fun _ hs _ E hl T o h =>
          (∑ x ∈ square o h,
            rotorCoeffNorm (momentPolynomial E.P (E.T0 T)
              (runProfile hs l hl A x) m)) / (square o h).card ≤
              C*(H+l)^(-2 : ℝ) + δ

/-- Inductive descent by arithmetic descendants (P2:L5418–5422).
The bound at separated descendants uses the positive-degree trace result;
constants form the base case. -/
def TiltDegreeDescent.Stmt : Prop :=
  Tilt.ForLargeRules fun r =>
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ H ≥ H₀, ∀ m : ℕ, 0 < m →
      (∀ k < m, DegreeMoments r H k) → DegreeMoments r H m

/-- All polynomial moments in spatial mean, P2:L5288–5293. -/
def TiltMoments.Stmt : Prop :=
  Tilt.ForLargeRules fun r =>
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ H ≥ H₀,
    ∀ (j : ℕ) (A : Finset (Site 0 0)), A.Nonempty →
    ∀ f : (n : ℕ) → MvPolynomial (A × Fin n) ℝ,
    ∀ δ : ℝ, 0 < δ →
      UniformTilts r H j fun s hs _ E hj T o h =>
        meanGap E.P (E.T0 T) (square o h)
          (fun x z => MvPolynomial.eval (runProfile hs j hj A x z) (f s.n)) ≤ δ

/-- Mean p-th transport cost in the Euclidean profile norm (P2:L5294–5298,
L5424). Couplings are chosen over the finite anchor set. No exact optimizer
or probability measure on a varying profile carrier is selected. -/
def TiltMomentTransport.Stmt : Prop :=
  Tilt.ForLargeRules fun r =>
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ H ≥ H₀,
    ∀ (j : ℕ) (A : Finset (Site 0 0)), A.Nonempty →
    ∀ p : ℝ, 1 ≤ p → ∀ δ : ℝ, 0 < δ →
      UniformTilts r H j fun s hs _ E hj T o h =>
        let V := EuclideanSpace ℝ (A × Fin s.n)
        let D := square o h
        ∃ π : D → Measure (V × V),
          (∀ x : D, Bg.IsCoupling ((E.T0 T).map (runProfile hs j hj A x.val))
            (E.P.map (runProfile hs j hj A x.val)) (π x)) ∧
          (∑ x : D, ∫⁻ z, edist z.1 z.2 ^ p ∂π x) / (D.card : ℝ≥0∞) ≤
            ENNReal.ofReal δ

end SigmaModel

