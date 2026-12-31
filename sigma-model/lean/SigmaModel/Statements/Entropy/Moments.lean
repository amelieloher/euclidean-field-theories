module

public import SigmaModel.Statements.Bg.Laws.Wasserstein
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Moment determination and transport
Node b.tilt.momenttransport, P2:L5424–5425. The comparison measure alone is
assumed to have exponential moments. Transport is expressed by approximate
couplings, with extended costs, in the Euclidean product metric of P2:L5225.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace SigmaModel

/-- One-sided moment determinacy. The other law gains exponential integrability
from equality of the even coordinate moments and monotone convergence of cosh.
P2:L5424. -/
def EntropyMomentDeterminate.Stmt : Prop :=
  ∀ (D : Type*) [Fintype D] (μ ν : Measure (EuclideanSpace ℝ D))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
    (∀ k : ℕ, Integrable (fun x => ‖x‖ ^ k) μ ∧ Integrable (fun x => ‖x‖ ^ k) ν) →
    (∀ i : D, ∃ c : ℝ, 0 < c ∧ Integrable (fun x => Real.exp (c * |x i|)) ν) →
    (∀ a : D → ℕ, (∫ x, ∏ i, x i ^ a i ∂μ) = ∫ x, ∏ i, x i ^ a i ∂ν) →
    μ = ν

/-- Under uniform higher moments, weak limits preserve all fixed monomials.
The additional exponential bound passes to the limit by bounded truncations.
P2:L5424. -/
def EntropyWeakMoments.Stmt : Prop :=
  ∀ (D : Type*) [Fintype D]
    (μ : ℕ → ProbabilityMeasure (EuclideanSpace ℝ D))
    (ν : ProbabilityMeasure (EuclideanSpace ℝ D)),
    Tendsto μ atTop (𝓝 ν) →
    (∀ k : ℕ, ∃ C : ℝ, ∀ j, Integrable (fun x => ‖x‖ ^ k) (μ j).toMeasure ∧
      (∫ x, ‖x‖ ^ k ∂(μ j).toMeasure) ≤ C) →
    (∀ k : ℕ, Integrable (fun x => ‖x‖ ^ k) ν.toMeasure) ∧
    (∀ a : D → ℕ,
      Tendsto (fun j => ∫ x, ∏ i, x i ^ a i ∂(μ j).toMeasure) atTop
        (𝓝 (∫ x, ∏ i, x i ^ a i ∂ν.toMeasure))) ∧
    ∀ (i : D) (c C : ℝ), 0 < c →
      (∀ j, Integrable (fun x => Real.exp (c * |x i|)) (μ j).toMeasure ∧
        (∫ x, Real.exp (c * |x i|) ∂(μ j).toMeasure) ≤ C) →
      Integrable (fun x => Real.exp (c * |x i|)) ν.toMeasure ∧
        (∫ x, Real.exp (c * |x i|) ∂ν.toMeasure) ≤ C

/-- Two sequences with the same weak limit and bounded higher moments admit
couplings with vanishing p-th cost. Finite small-diameter partitions whose
boundaries are null under the limit suffice. P2:L5424. -/
def EntropyWeakTransport.Stmt : Prop :=
  ∀ (D : Type*) [Fintype D]
    (μ ν : ℕ → ProbabilityMeasure (EuclideanSpace ℝ D))
    (ξ : ProbabilityMeasure (EuclideanSpace ℝ D)),
    Tendsto μ atTop (𝓝 ξ) → Tendsto ν atTop (𝓝 ξ) →
    (∀ k : ℕ, ∃ C : ℝ, ∀ j,
      Integrable (fun x => ‖x‖ ^ k) (μ j).toMeasure ∧
      Integrable (fun x => ‖x‖ ^ k) (ν j).toMeasure ∧
      (∫ x, ‖x‖ ^ k ∂(μ j).toMeasure) + (∫ x, ‖x‖ ^ k ∂(ν j).toMeasure) ≤ C) →
    ∀ p : ℝ, 1 ≤ p → ∀ ε : ℝ≥0∞, 0 < ε →
      ∃ N : ℕ, ∀ j ≥ N, ∃ π : Measure (EuclideanSpace ℝ D × EuclideanSpace ℝ D),
        Bg.IsCoupling (μ j).toMeasure (ν j).toMeasure π ∧
          (∫⁻ z, edist z.1 z.2 ^ p ∂π) ≤ ε

/-- Uniform finite moment test for a small transport cost. The bound sequence
and the reference exponential bound precede the degree cutoff and tolerance.
The proof is the compactness argument at P2:L5424; positivity of the tolerance
is indispensable. -/
def EntropyMomentTransport.Stmt : Prop :=
  ∀ (D : Type*) [Fintype D] (M : ℕ → ℝ) (c C : ℝ), 0 < c →
    ∀ p : ℝ, 1 ≤ p → ∀ ε : ℝ≥0∞, 0 < ε →
    ∃ (K : ℕ) (δ : ℝ), 0 < δ ∧
      ∀ (μ ν : Measure (EuclideanSpace ℝ D))
        [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
        (∀ k : ℕ, Integrable (fun x => ‖x‖ ^ k) μ ∧ Integrable (fun x => ‖x‖ ^ k) ν ∧
          (∫ x, ‖x‖ ^ k ∂μ) + (∫ x, ‖x‖ ^ k ∂ν) ≤ M k) →
        (∀ i : D, Integrable (fun x => Real.exp (c * |x i|)) ν ∧
          (∫ x, Real.exp (c * |x i|) ∂ν) ≤ C) →
        (∀ a : D → ℕ, (∑ i, a i) ≤ K →
          |(∫ x, ∏ i, x i ^ a i ∂μ) - (∫ x, ∏ i, x i ^ a i ∂ν)| ≤ δ) →
        ∃ π : Measure (EuclideanSpace ℝ D × EuclideanSpace ℝ D),
          Bg.IsCoupling μ ν π ∧ (∫⁻ z, edist z.1 z.2 ^ p ∂π) ≤ ε

/-- The spatial average version used at P2:L5424. Uniform high moments are
sitewise, as supplied by P2:L4980–4992. The selection of couplings takes place
on each finite anchor set and uses no optimizer or measurable choice of plans. -/
def EntropyMeanTransport.Stmt : Prop :=
  ∀ (D : Type*) [Fintype D] (N : ℕ → ℕ), (∀ j, 0 < N j) →
    ∀ (μ ν : (j : ℕ) → Fin (N j) → Measure (EuclideanSpace ℝ D))
      [∀ j i, IsProbabilityMeasure (μ j i)] [∀ j i, IsProbabilityMeasure (ν j i)],
      (∀ k : ℕ, ∃ C : ℝ, ∀ j i,
        Integrable (fun x => ‖x‖ ^ k) (μ j i) ∧ Integrable (fun x => ‖x‖ ^ k) (ν j i) ∧
        (∫ x, ‖x‖ ^ k ∂μ j i) + (∫ x, ‖x‖ ^ k ∂ν j i) ≤ C) →
      (∀ i : D, ∃ c C : ℝ, 0 < c ∧ ∀ j a,
        Integrable (fun x => Real.exp (c * |x i|)) (ν j a) ∧
        (∫ x, Real.exp (c * |x i|) ∂ν j a) ≤ C) →
      (∀ a : D → ℕ, Tendsto (fun j =>
        (∑ i : Fin (N j),
          |(∫ x, ∏ l, x l ^ a l ∂μ j i) - (∫ x, ∏ l, x l ^ a l ∂ν j i)|) / (N j : ℝ))
        atTop (𝓝 0)) →
      ∀ p : ℝ, 1 ≤ p → ∀ ε : ℝ≥0∞, 0 < ε →
        ∃ J : ℕ, ∀ j ≥ J,
          ∃ π : Fin (N j) → Measure (EuclideanSpace ℝ D × EuclideanSpace ℝ D),
            (∀ i, Bg.IsCoupling (μ j i) (ν j i) (π i)) ∧
            (∑ i, ∫⁻ z, edist z.1 z.2 ^ p ∂π i) / (N j : ℝ≥0∞) ≤ ε

end SigmaModel

