module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Choice of the level for an upper-tail crossing -/

@[expose] public section

namespace KPZ

/-- **Lemma 11.9.** For `0 < c ≤ 1` and
`0 < ζ ≤ 1/100`, let `p : [1,∞) → (0,1]` satisfy
`exp(-u²/c) ≤ p(u) ≤ exp(-cu)/c`. There is `C(c)` such that for every `z₀ ≥ C` some
`z ∈ [z₀,z₀⁸]` satisfies `p(49z/50) ≤ p(z)^(3/4)` and
`p((1+ζ/2)z) ≤ p(z)^(1+ζ/8)`.

The function is real-valued on the line and constrained for `u ≥ 1`. The threshold is chosen
at least two, so all evaluations are in the source domain. The quantifiers for `ζ` and `p`
follow the threshold to express its independence of both. -/
def exists_level_of_quadratic_lower_exponential_upper.Stmt : Prop :=
  ∀ c : ℝ, 0 < c → c ≤ 1 → ∃ C : ℝ, 2 ≤ C ∧
    ∀ (ζ : ℝ) (p : ℝ → ℝ), 0 < ζ → ζ ≤ 1 / 100 →
      (∀ u ≥ 1, p u ∈ Set.Ioc 0 1 ∧ Real.exp (-u ^ 2 / c) ≤ p u ∧
        p u ≤ Real.exp (-c * u) / c) →
    ∀ z₀ ≥ C, ∃ z ∈ Set.Icc z₀ (z₀ ^ (8 : ℕ)),
      p ((49 / 50) * z) ≤ p z ^ (3 / 4 : ℝ) ∧
      p ((1 + ζ / 2) * z) ≤ p z ^ (1 + ζ / 8)

end KPZ
