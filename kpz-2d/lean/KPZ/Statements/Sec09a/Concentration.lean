module

public import KPZ.Defs.Sec09a.Setting
public import KPZ.Statements.Window
public import Mathlib.Probability.Moments.Variance

/-!
# Concentration and high values at a new maximum: Lemma 9.8 and Lemma 9.9

Conventions as in `Sec09a/Deficit.lean`: parameters `(d, v) ∈ 𝔉_±(Cw)` on the plane, constants
depending on `Cw`, `η` and the named parameters. `sd[𝔉_s] = √Var[𝔉_s]` (`𝔉_s ∈ L²`,
`Foundations.TwoEndedIntegrable`). A median of `𝔉_s` is any `m` with
`P[𝔉_s ≤ m] ≥ 1/2 ≤ P[𝔉_s ≥ m]`; for `s > 2` the law of `𝔉_s` has a continuous, strictly
increasing distribution function (Lemma 8.2), so the median is unique.

The noise is a regular white noise (`IsRegularWhiteNoise`). The proofs evaluate the noise at
random arguments (random densities on random sets of pairs, maximisers chosen from the noise,
splices of independent intervals), and only for a regular noise do such evaluations not depend on
the version of the noise. Nothing is lost: every white noise has a regular version with the same
finite-dimensional laws (`Foundations.RegularVersion`), and the laws of the heights are the same
for both (`Foundations.TwoEndedLaw`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ

/-- **Lemma 9.8** (Concentration).

"For every `Λ ≥ 2` there are `C, c, α₀ > 0` with the following property. Let `s ≥ 4` be an integer
and let `b ≥ 1`, `α ∈ [α₀, b/C]` be reals such that `Â(j) ≤ Λb` for all integers
`4 ≤ j ≤ s + 2⌈se^{3α}⌉`. Then `P[𝔉_s > γ̄s + (2Λ+1)b] ≤ e^{-α}`,
`P[|𝔉_s - med 𝔉_s| > zb] ≤ 2e^{-cα min(z², z)}` `(z ≥ 0)`, and in particular `sd[𝔉_s] ≤ Cb/√α`."

Lean form: the second bound holds for every median `m`. -/
def Concentration.Stmt : Prop :=
  ∀ η : Mollifier, ∀ Cw : ℝ, 1 ≤ Cw → ∀ Λ : ℝ, 2 ≤ Λ →
  ∃ C c α₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < α₀ ∧
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
  ∀ d v : ℝ, TwoSidedWindow Cw d v →
  ∀ s : ℕ, 4 ≤ s → ∀ b α : ℝ, 1 ≤ b → α₀ ≤ α → α ≤ b / C →
    (∀ j : ℕ, 4 ≤ j → (j : ℝ) ≤ s + 2 * ⌈(s : ℝ) * Real.exp (3 * α)⌉ →
      hatGrowthSize η d v P ξ j ≤ Λ * b) →
    P.real {ω | velocity η d v P ξ * s + (2 * Λ + 1) * b < twoEndedHeight η d v ξ 0 s 0 0 ω} ≤
        Real.exp (-α) ∧
    (∀ m : ℝ, 1 / 2 ≤ P.real {ω | twoEndedHeight η d v ξ 0 s 0 0 ω ≤ m} →
      1 / 2 ≤ P.real {ω | m ≤ twoEndedHeight η d v ξ 0 s 0 0 ω} →
      ∀ z : ℝ, 0 ≤ z →
        P.real {ω | z * b < |twoEndedHeight η d v ξ 0 s 0 0 ω - m|} ≤
          2 * Real.exp (-(c * α * min (z ^ 2) z))) ∧
    Real.sqrt (variance (twoEndedHeight η d v ξ 0 s 0 0) P) ≤ C * b / Real.sqrt α

/-- **Lemma 9.9** (High values at a new maximum).

"Let `δ ∈ (0, 1/100)` and `z ≥ 0`. There are `c > 0` and `s₀`, depending on `δ`, `z`, `u⋆` and
`η`, such that for every new maximum `s ≥ s₀` of `Â(j)/j^δ`, `P[𝔉_s ≥ γ̄s + zÂ(s)] ≥ c`."

A new maximum is `IsRatioMax … δ s s` (Section 9.1). -/
def HighValueAtNewMax.Stmt : Prop :=
  ∀ η : Mollifier, ∀ Cw : ℝ, 1 ≤ Cw → ∀ δ : ℝ, 0 < δ → δ < 1 / 100 → ∀ z : ℝ, 0 ≤ z →
  ∃ c s₀ : ℝ, 0 < c ∧
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
  ∀ d v : ℝ, TwoSidedWindow Cw d v →
  ∀ s : ℕ, s₀ ≤ s → IsRatioMax η d v P ξ δ s s →
    c ≤ P.real {ω | velocity η d v P ξ * s + z * hatGrowthSize η d v P ξ s ≤
      twoEndedHeight η d v ξ 0 s 0 0 ω}

end KPZ
