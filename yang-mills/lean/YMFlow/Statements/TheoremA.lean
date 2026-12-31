module

public import YMFlow.Defs.Scales
public import YMFlow.Defs.Correlation

/-!
# Theorem A: the statement for the Core and the public statement

`CoreTheoremA` is what the Core proves from one term `K` of `Construction N (1/4)`; it speaks
about the block factor `b` and the side unit `L₀` of `K`. `TheoremA` is the public statement, with
no construction in it. This file contains the statements only. `Proofs/TheoremA.lean` proves that the first, together
with a construction for every `N ≥ 2`, gives the second. The final theorem is `YMFlowBridge.theoremA`.
-/

@[expose] public section

noncomputable section

namespace YMFlow

open MeasureTheory
open scoped ENNReal

/-- The Core's target for Theorem A (sections/01-results.tex:22-28, 45; sections/04-energy.tex:224-235),
for one construction `K` with the printed tolerance `1/4`, its block factor `b` and its side unit `L₀`:
there are `δ > 0`, a natural number `j`, `c > 0` and `β̄` such that for every `β ≥ β̄` there is a natural
number `M` with `b^M ≤ R_e < b^{M+1}`, and every infinite-volume limit along the multiples of
`L₀ b^j b^M` has `ξ ≥ c β^{-51/121} exp(12π²β/(11N²))`. Theorem B (t.flow, sections/01-results.tex:45)
is to be stated later with the same `δ` and `j` (so `L₁ = L₀ b^j`), and the two statements are to be
fixed together; this statement chooses `δ` and `j` for Theorem A alone. -/
def CoreTheoremA : Prop :=
  ∀ (N : ℕ) (K : Construction N (1 / 4)), ∃ δ : ℝ, 0 < δ ∧ ∃ j : ℕ, ∃ c : ℝ, 0 < c ∧
    ∃ βbar : ℝ, ∀ β : ℝ, βbar ≤ β → ∃ M : ℕ,
      (K.b : ℝ) ^ M ≤ exitRadius N δ β ∧ exitRadius N δ β < (K.b : ℝ) ^ (M + 1) ∧
      ∀ μ : ProbabilityMeasure (Field ℤ (SU N)), IsInfiniteVolumeLimit N β (K.sideA j M) μ →
        ENNReal.ofReal (c * β ^ (-(51 : ℝ) / 121) * Real.exp (oneLoopExponent N β)) ≤
          correlationLength μ

/-- Theorem A for one `N` (sections/01-results.tex:24-26): "There are $c>0$ and $\bar\beta<\infty$,
depending only on~$N$, such that for every $\beta\ge\bar\beta$ and every infinite-volume
limit~$\mu_\beta$, $\xi(\beta)\ge c\,\beta^{-51/121}\exp(\frac{12\pi^2}{11N^2}\beta)$." The limits are
taken along the sides of Theorem t.flow (sections/01-results.tex:20, 32, 45): the multiples of
`L₁ bᴹ`, where `M` is the natural number with `bᴹ ≤ R_e < bᴹ⁺¹`. Here the odd `b ≥ 3`, the multiple
`L₁` of four and `δ` are existential; in the proof they are the block factor of the construction,
`L₀ b^j` and the `δ` of `CoreTheoremA`. -/
def TheoremAFor (N : ℕ) : Prop :=
  ∃ b L₁ : ℕ+, 3 ≤ (b : ℕ) ∧ Odd (b : ℕ) ∧ 4 ∣ (L₁ : ℕ) ∧ ∃ δ : ℝ, 0 < δ ∧
    ∃ c : ℝ, 0 < c ∧ ∃ βbar : ℝ, 0 < βbar ∧ ∀ β : ℝ, βbar ≤ β → ∃ M : ℕ,
      ((b : ℕ) : ℝ) ^ M ≤ exitRadius N δ β ∧ exitRadius N δ β < ((b : ℕ) : ℝ) ^ (M + 1) ∧
      ∀ μ : ProbabilityMeasure (Field ℤ (SU N)), IsInfiniteVolumeLimit N β (L₁ * b ^ M) μ →
        ENNReal.ofReal (c * β ^ (-(51 : ℝ) / 121) * Real.exp (oneLoopExponent N β)) ≤
          correlationLength μ

/-- **Theorem A** (t.xi, sections/01-results.tex:22-28), for every `N ≥ 2`. -/
def TheoremA : Prop := ∀ N : ℕ, 2 ≤ N → TheoremAFor N

end YMFlow
