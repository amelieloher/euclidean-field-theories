module

public import SigmaModel.Statements.Drift.Scales

/-!
# l.drift.product, l.drift.product/sums, L2684–2713

The paper uses bounded increments and `b_i = B_i + O(1)` from Theorem B.
The hypotheses below expose just these consequences for use also in a prefix.
-/

@[expose] public section

namespace SigmaModel

/-- l.drift.product/sums, L2684–2689 and L2699–2707. The scale at every index
in the interval, including its endpoint, uses the same beta and L. -/
def DriftReciprocalSums.Stmt : Prop :=
  ∀ (n L : ℕ), 3 ≤ n → 2 ≤ L → ∀ K : ℝ, 0 ≤ K →
    ∃ C T : ℝ, 0 < C ∧ 0 < T ∧
      ∀ (β : ℝ) (k j : ℕ) (b B : ℕ → ℝ), k < j → T ≤ B j →
        (∀ i ∈ Finset.Icc k j, IsRemaining n β ((L : ℝ) ^ i) (B i) ∧
          0 < b i ∧ |b i - B i| ≤ K) →
        (∀ i ∈ Finset.Ico k j, |b (i + 1) - b i| ≤ K) →
        (∑ i ∈ Finset.Ico k j, ((b i)⁻¹ ^ 2 + |(b (i + 1))⁻¹ - (b i)⁻¹|)) ≤ C / B j ∧
        |stiffGamma n L * (∑ i ∈ Finset.Ico k j, (b i)⁻¹) - Real.log (B k / B j)| ≤
          C / B j

/-- l.drift.product, L2690–2696 and L2708–2712. `U` bounds all partial sums of
`u` beginning at `k`; `E` bounds the individual error `ε`. The error in
the conclusion is relative and uniform in `B k / B j`. -/
def DriftProduct.Stmt : Prop :=
  ∀ (n L : ℕ), 3 ≤ n → 2 ≤ L → ∀ K lambda U E : ℝ, 0 ≤ K → 0 ≤ U → 0 ≤ E →
    ∃ C T : ℝ, 0 < C ∧ 0 < T ∧
      ∀ (β : ℝ) (k j : ℕ) (b B u ε : ℕ → ℝ), k < j → T ≤ B j →
        (∀ i ∈ Finset.Icc k j, IsRemaining n β ((L : ℝ) ^ i) (B i) ∧
          0 < b i ∧ |b i - B i| ≤ K) →
        (∀ i ∈ Finset.Ico k j, |b (i + 1) - b i| ≤ K) →
        (∀ m ∈ Finset.Icc k j, |∑ i ∈ Finset.Ico k m, u i| ≤ U) →
        (∀ i ∈ Finset.Ico k j, |ε i| ≤ E / b i ^ 2) →
        ∃ δ : ℝ, |δ| ≤ C / B j ∧
          (∏ i ∈ Finset.Ico k j, (1 - (lambda * Real.log L + u i) / b i + ε i)) =
            (B j / B k) ^ (lambda / (((n : ℝ) - 2) / (2 * Real.pi))) * (1 + δ)

/-- l.drift.product/sums, L2687–2689, used at L4260 and L4661.
The logarithmic weight is `1 + log B_i` of L2725. -/
def DriftLogWeightedSums.Stmt : Prop :=
  ∀ (n L : ℕ), 3 ≤ n → 2 ≤ L → ∀ K : ℝ, 0 ≤ K →
    ∃ C T : ℝ, 0 < C ∧ 1 < T ∧
      ∀ (β : ℝ) (k j : ℕ) (b B : ℕ → ℝ), k < j → T ≤ B j →
        (∀ i ∈ Finset.Icc k j, IsRemaining n β ((L : ℝ) ^ i) (B i) ∧
          0 < b i ∧ |b i - B i| ≤ K) →
        (∀ i ∈ Finset.Ico k j, |b (i + 1) - b i| ≤ K) →
        (∑ i ∈ Finset.Ico k j, (1 + Real.log (B i)) ^ 2 / b i) ≤
          C * (1 + Real.log (B k)) ^ 3

end SigmaModel

