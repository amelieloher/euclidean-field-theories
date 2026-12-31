module

public import SigmaModel.Statements.Entropy.Relative

/-!
# Window averages at small entropy cost
Nodes b.tilt.entropy, b.tilt.productKL, b.tilt.pinsker, u.tilt.positive,
P2:L5346–5351, L5355–5357, L5370–5374, L5565–5573 and L5763–5766.
A family within a single colour has independent
reference windows given the exterior. Counting and geometry of compact labels
are left to the Section 10 architect.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace SigmaModel

/-- Exponential counting on one colour of translates, P2:L5565–5573.
The intersection bound for each subfamily includes the empty intersection.
The summation is over arbitrary finite anchor positions. -/
def EntropyEventCount.Stmt : Prop :=
  ∀ (X I : Type*) [MeasurableSpace X] [Fintype I]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (A : I → Set X) (p : ℝ), 0 ≤ p → p ≤ 1 →
    (∀ i, MeasurableSet (A i)) → klDiv μ ν ≠ ∞ →
    (∀ J : Finset I, ν.real (⋂ i ∈ J, A i) ≤ p ^ J.card) →
    (∑ i, μ.real (A i)) ≤ (klDiv μ ν).toReal +
      (Fintype.card I : ℝ) * (Real.exp 1 - 1) * p

/-- Integrated TV error squared for a single disjoint family of windows
given a common exterior (P2:L5346–5351, L5763). Summing over a bounded number
of colours and Cauchy–Schwarz gives the paper's mean square-root estimate. -/
def EntropyWindowSquare.Stmt : Prop :=
  ∀ (W I : Type*) [MeasurableSpace W] [Fintype I]
    (X : I → Type*) [∀ i, MeasurableSpace (X i)]
    [∀ i, MeasurableSpace.CountablyGenerated (X i)]
    (μ ν : Measure W) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (κ η : Kernel W (∀ i, X i)) [IsMarkovKernel κ] [IsMarkovKernel η]
    (π : ∀ i, Kernel W (X i)) [∀ i, IsMarkovKernel (π i)],
    (∀ w, η w = Measure.pi (fun i => π i w)) →
    2 * (∑ i, ∫⁻ w, Bg.tv ((κ.map (fun x => x i)) w) (π i w) ^ 2 ∂μ) ≤
      klDiv (μ ⊗ₘ κ) (ν ⊗ₘ η)

/-- Abstract final restoration error for many windows in a square. Costs on
colours need only sum to the bound from `EntropyWindowSquare`. The denominator
is the square area, and the set of centres may be empty (P2:L5763–5766). -/
def EntropyMeanWindowBound.Stmt : Prop :=
  ∀ (W I : Type*) [MeasurableSpace W] [Fintype I]
    (μ : Measure W) [IsProbabilityMeasure μ]
    (d : I → W → ℝ≥0∞) (h : ℕ) (C K : ℝ≥0∞),
    0 < h → (Fintype.card I : ℝ≥0∞) ≤ (h : ℝ≥0∞) ^ 2 →
    C < ∞ → K < ∞ → (∀ i, Measurable (d i)) → (∀ i w, d i w ≤ 1) →
    2 * (∑ i, ∫⁻ w, d i w ^ 2 ∂μ) ≤ C * K →
    (∑ i, ∫⁻ w, d i w ∂μ) / (h : ℝ≥0∞) ^ 2 ≤
      (C * K / 2) ^ (1 / 2 : ℝ) / (h : ℝ≥0∞)

/-- Averaging a bound over one chosen centre per nonempty trimmed square.
In P2:L5355–5357, L5370–5374 the score is the positive moment discrepancy.
No selection measurability over random fields is needed: centres range over
a finite product of deterministic vertex sets. The empty family is allowed. -/
def EntropyWindowSelection.Stmt : Prop :=
  ∀ (I : Type*) [Fintype I] (X : I → Type*) [∀ i, Fintype (X i)]
    [∀ i, Nonempty (X i)] (f : ∀ i, X i → ℝ),
    ∃ choice : ∀ i, X i,
      ∀ i, (∑ x, f i x) / (Fintype.card (X i) : ℝ) ≤ f i (choice i)

end SigmaModel
