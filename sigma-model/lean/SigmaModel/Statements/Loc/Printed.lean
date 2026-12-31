module

public import SigmaModel.Statements.Loc.Prefix

/-! # l.loc.prefix/i with its threshold uniform in `H` (L2723, L2727–L2752) -/

@[expose] public section

namespace SigmaModel

/-- The first clause of l.loc.prefix, L2735–L2739, with the constants of L2723: the threshold `B₀` on the
remaining stiffness does not depend on `H`, nor on the two cutoffs. It implies `LocPrefixExtension.Stmt`.
The second clause is `LocActionDerivative` and `LocBlockDerivative`, with the smoothness of the density from
`BlockKernel`. -/
def LocPrefixUniform.Stmt : Prop :=
  ∀ (n L : ℕ), 3 ≤ n → 2 ≤ L → ∀ (C_L : ℝ), 3 ≤ C_L →
    ∀ (C : ℝ), 0 ≤ C → ∀ (K C₁ : ℝ), 0 < K → 0 < C₁ →
    ∀ Pper : ℝ, K + 3 < Pper → ∃ B₀ : ℝ, 1 < B₀ ∧
    ∀ (P Dlog H : ℝ), 2 ≤ H →
    ∀ (β : ℝ), H ≤ β → ∀ (B b : ℕ → ℝ),
    let N := gridTop n L H β
    let s : StepScales n := ⟨L, H, P, Dlog, N⟩
    (∀ k ≤ N, IsRemaining n β ((L : ℝ) ^ k) (B k) ∧ |b k - B k| ≤ C) →
    ∀ (i j t w : ℕ), 3 ≤ t → 3 ≤ w → B₀ ≤ B i →
    LocMarginAt L N i j t w (B i) Pper →
    ∃ J ≤ j,
      (∀ k ≤ i, k + ⌈C₁ * Real.log (Real.log (b k))⌉₊ + 2 ≤ J) ∧
      ∀ k ≤ J,
        L ^ (j - k) ∣ t / L ^ k ∧ L ^ (j - k) ∣ w / L ^ k ∧
        (b k) ^ K ≤ (L : ℝ) ^ (j - k) ∧
        C_L * s.M k ≤ (t : ℝ) / (L : ℝ) ^ k ∧
        C_L * s.M k ≤ (w : ℝ) / (L : ℝ) ^ k

end SigmaModel
