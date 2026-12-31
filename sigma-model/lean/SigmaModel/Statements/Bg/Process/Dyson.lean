module

public import SigmaModel.Statements.Bg.Process.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# b.sphere-heat

Bounded-potential evolution used in the conjugation of the generator at L220–L226.
Only continuous tests are used: the series acts on C(X), and nothing has to be smooth.
-/

@[expose] public section

open MeasureTheory Filter
open scoped NNReal Topology Interval

namespace SigmaModel.Bg

noncomputable section

/-- Terms of the ordered perturbation series in the supremum norm. -/
def processDysonTerm {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (P : ℝ≥0 → C(X, ℝ) →L[ℝ] C(X, ℝ)) (W f : C(X, ℝ)) :
    ℕ → ℝ≥0 → C(X, ℝ)
  | 0, t => P t f
  | j + 1, t => ∫ s in (0 : ℝ)..(t : ℝ), P ((t : ℝ) - s).toNNReal
      (W * processDysonTerm P W f j s.toNNReal)

/-- Bounded perturbation on continuous tests. The factorial bound has no auxiliary
constant. Nonnegative potentials give positive series terms. The generator claim
requires only the free derivative at zero, supplied by `SpinPolynomialHeat` on polynomials. -/
def ProcessDyson.Stmt : Prop :=
  ∀ {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (P : ℝ≥0 → C(X, ℝ) →L[ℝ] C(X, ℝ)) (W : C(X, ℝ)),
    IsProcessFeller P →
    (∀ f j, Continuous (processDysonTerm P W f j) ∧
      ∀ t, ‖processDysonTerm P W f j t‖ ≤ ‖f‖ * (‖W‖ * (t : ℝ)) ^ j / j.factorial) ∧
    ∃ Q : ℝ≥0 → C(X, ℝ) →L[ℝ] C(X, ℝ),
      IsProcessC0 C(X, ℝ) Q ∧
      (∀ f t, HasSum (fun j => processDysonTerm P W f j t) (Q t f)) ∧
      ((∀ x, 0 ≤ W x) → ∀ t f, (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ Q t f x) ∧
      ∀ f g, HasProcessGenerator P f g → HasProcessGenerator Q f (g + W * f)

/-- Domination of the bounded perturbation by the free flow. It carries the fourth moment of the free heat over to
the Gibbs heat. -/
def ProcessDysonDomination.Stmt : Prop :=
  ∀ {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (P Q : ℝ≥0 → C(X, ℝ) →L[ℝ] C(X, ℝ)) (W : C(X, ℝ)), IsProcessFeller P →
    (∀ f t, HasSum (fun j => processDysonTerm P W f j t) (Q t f)) →
    ∀ f, (∀ x, 0 ≤ f x) → ∀ (t : ℝ≥0) x, Q t f x ≤ Real.exp (‖W‖ * t) * P t f x

end

end SigmaModel.Bg
