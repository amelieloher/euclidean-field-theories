module

public import YMFlow.Defs.Scales
public import YMFlow.Defs.Correlation

/-!
# Theorem M1: the statement for the Core and the public statement

Theorem M1 is not in the paper. It is weaker than Theorem A, and it was proved first. `CoreTheoremM1` is what its
proof gives from one term `K` of `Construction N ε` with `ε = min(1/4, η/6)`; it speaks about the block
factor `b`, the number `β_*` and the side unit `L₀` of `K`. `TheoremM1` is the public statement, with
no construction in it. This file contains the statements only. `Proofs/TheoremM1.lean` proves that the first, together
with constructions for every `N ≥ 2` and every `0 < ε ≤ 1/4`, gives the second, and that `TheoremA` gives
`TheoremM1`. The final theorem is `YMFlowBridge.theoremM1`.
-/

@[expose] public section

noncomputable section

namespace YMFlow

open MeasureTheory
open scoped ENNReal

/-- The Core's target for Theorem M1 (the working note for M1, Theorem M1 in Section 1, proved as
Statement 9.7): for `0 < η < 1` and one construction `K` with the tolerance `ε = min(1/4, η/6)`, there
is `β̄` such that for every `β ≥ β̄`, with `n = ⌊(β - β_*)/(κ log b)⌋` and `L₂ = L₀ bⁿ`, every
infinite-volume limit along the multiples of `L₂` has `ξ ≥ exp((1 - η) β/κ)`,
`β/κ = 12π²β/(11N²)`. -/
def CoreTheoremM1 : Prop :=
  ∀ (N : ℕ) (η : ℝ), 0 < η → η < 1 → ∀ K : Construction N (min (1 / 4) (η / 6)),
    ∃ βbar : ℝ, ∀ β : ℝ, βbar ≤ β →
      ∀ μ : ProbabilityMeasure (Field ℤ (SU N)), IsInfiniteVolumeLimit N β (K.sideM1 β) μ →
        ENNReal.ofReal (Real.exp ((1 - η) * oneLoopExponent N β)) ≤ correlationLength μ

/-- Theorem M1 for one `N` (the working note for M1, Section 1; not in the paper): for `0 < η < 1` there is
`β̄ > 0` such that for `β ≥ β̄` there is an even `L₂` such that every infinite-volume limit along the
multiples of `L₂` has `ξ ≥ exp((1 - η) 12π²β/(11N²))`. The direct proof gives `L₂ = L₀ bⁿ` with `n`
fixed by `β` (`CoreTheoremM1`); the proof from Theorem A gives `L₂ = L₁ b^M`. -/
def TheoremM1For (N : ℕ) : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 → ∃ βbar : ℝ, 0 < βbar ∧ ∀ β : ℝ, βbar ≤ β →
    ∃ L₂ : ℕ+, 2 ∣ (L₂ : ℕ) ∧ ∀ μ : ProbabilityMeasure (Field ℤ (SU N)),
      IsInfiniteVolumeLimit N β L₂ μ →
        ENNReal.ofReal (Real.exp ((1 - η) * oneLoopExponent N β)) ≤ correlationLength μ

/-- **Theorem M1**, for every `N ≥ 2`. -/
def TheoremM1 : Prop := ∀ N : ℕ, 2 ≤ N → TheoremM1For N

end YMFlow
