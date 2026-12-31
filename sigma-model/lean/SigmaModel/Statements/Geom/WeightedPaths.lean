module

public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# b.tilt.weightedpaths, P2:L5661–5666, L5713–5737, L5745–5757

A path may use distinct parallel labelled edges (different exceptional sets).
A common finite universe covers all levels by putting zero weight on unused edges.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel

/-- One-step sum over all outgoing edges. -/
noncomputable def pathRow {X E : Type} [DecidableEq X] [Fintype E]
    (src dst : E → X) (w : E → ℝ) (f : X → ℝ) (x : X) : ℝ :=
  ∑ e, if src e = x then w e * f (dst e) else 0

/-- Finite path weight with the endpoints made explicit, including length zero. -/
noncomputable def pathProduct {X E : Type} [DecidableEq X] (k : ℕ)
    (src dst : E → X) (w : ℕ → E → ℝ) (v : Fin (k + 1) → X) (e : Fin k → E) : ℝ :=
  if ∀ l : Fin k, src (e l) = v l.castSucc ∧ dst (e l) = v l.succ then
    ∏ l : Fin k, w l (e l)
  else 0

/-- Pointwise path expansion for a nonnegative recurrence, at any fractional
power 0<p≤1. At p=1 the ordinary endpoint sum in P2:L5661 follows directly. -/
def WeightedPathExpansion.Stmt : Prop :=
  ∀ (X E : Type) [Fintype X] [Fintype E] [DecidableEq X] (k : ℕ)
    (src dst : E → X) (w : ℕ → E → ℝ) (d : ℕ → X → ℝ),
    (∀ l e, 0 ≤ w l e) → (∀ l x, 0 ≤ d l x) →
    (∀ l < k, ∀ x, d l x ≤ pathRow src dst (w l) (d (l + 1)) x) →
    ∀ (p : ℝ), 0 < p → p ≤ 1 → ∀ x : X,
      d 0 x ^ p ≤
        ∑ v : Fin (k + 1) → X, ∑ e : Fin k → E,
          if v 0 = x then (pathProduct k src dst w v e * d k (v (Fin.last k))) ^ p
          else 0

/-- Summing deterministic path weights is bounded by the product of row sums.
Ordinary and exceptional edges may be pooled here, P2:L5745–5751. -/
def WeightedPathRows.Stmt : Prop :=
  ∀ (X E : Type) [Fintype X] [Fintype E] [DecidableEq X] (k : ℕ)
    (src dst : E → X) (w : ℕ → E → ℝ) (B : ℕ → ℝ),
    (∀ l e, 0 ≤ w l e) → (∀ l, 0 ≤ B l) →
    (∀ l < k, ∀ x, pathRow src dst (w l) (fun _ => 1) x ≤ B l) →
    ∀ x : X, (∑ v : Fin (k + 1) → X, ∑ e : Fin k → E,
      if v 0 = x then pathProduct k src dst w v e else 0) ≤ ∏ l : Fin k, B l

/-- P2:L5732: concavity for the ordinary probability weights.
Empty rows are excluded by the normalization. -/
def FractionalProbabilityRow.Stmt : Prop :=
  ∀ (m : ℕ) (w : Fin m → ℝ), (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
    ∀ (p : ℝ), 0 < p → p ≤ 1 → (∑ i, w i ^ p) ≤ (m : ℝ) ^ (1 - p)

/-- P2:L5747–5751. Summability of the exponentially small exceptional
corrections gives a uniform bound on finite products, retaining the
ordinary factor B at each depth. -/
def ExponentialPathProduct.Stmt : Prop :=
  ∀ (B C c : ℝ), 1 ≤ B → 0 ≤ C → 0 < c →
    ∃ D : ℝ, 0 < D ∧ ∀ (H : ℝ), 0 ≤ H → ∀ (r i : ℕ), r ≤ i →
      (∏ l ∈ Finset.Ico r i, (B + C * Real.exp (-c * (H + l)))) ≤ D * B ^ (i - r)

/-- P2:L5715–5720. A conditional moment bound is expressed by testing against
all nonnegative functions measurable before the next draw. Iterating it in
reverse time gives the product bound without conditioning on failures. -/
def AdaptedMomentProduct.Stmt : Prop :=
  ∀ (Ω : Type) [mΩ : MeasurableSpace Ω] (μ : Measure Ω)
    (m : ℕ → MeasurableSpace Ω), Monotone m → (∀ l, m l ≤ mΩ) →
    ∀ (k : ℕ) (f : Ω → ℝ≥0∞) (X : ℕ → Ω → ℝ≥0∞) (B : ℕ → ℝ≥0∞),
      @Measurable Ω ℝ≥0∞ (m 0) _ f →
      (∀ l < k, @Measurable Ω ℝ≥0∞ (m (l + 1)) _ (X l)) →
      (∀ l < k, B l ≠ ∞) →
      (∀ l < k, ∀ h : Ω → ℝ≥0∞, @Measurable Ω ℝ≥0∞ (m l) _ h →
        (∫⁻ ω, h ω * X l ω ∂μ) ≤ B l * ∫⁻ ω, h ω ∂μ) →
      (∫⁻ ω, f ω * ∏ l ∈ Finset.range k, X l ω ∂μ) ≤
        (∏ l ∈ Finset.range k, B l) * ∫⁻ ω, f ω ∂μ

/-- P2:L5663–5666. Linear strengths make the entire intermediate tail
exponentially small, uniformly in the lower and upper level. -/
def LinearStrengthExponentialTail.Stmt : Prop :=
  ∀ (a A c p : ℝ), 0 < a → a ≤ A → 0 < c → 0 ≤ p →
    ∃ C d : ℝ, 0 < C ∧ 0 < d ∧
    ∀ (H : ℝ), 1 ≤ H → ∀ B : ℕ → ℝ,
      (∀ l, a * (H + l) ≤ B l ∧ B l ≤ A * (H + l)) →
      ∀ i t : ℕ, i ≤ t →
        (∑ l ∈ Finset.Ico i t, (B l / B i) ^ p * Real.exp (-c * B (l + 1))) ≤
          C * Real.exp (-d * (H + i))

end SigmaModel
