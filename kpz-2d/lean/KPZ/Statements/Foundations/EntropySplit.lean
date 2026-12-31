module

public import KPZ.Defs.Sec09a.Information

/-!
# Conditional entropy and conditional information of a discrete variable: splitting and transport

Source: Section 9.1 (chain rule), used in Step 4 of the proof of Lemma 9.13.

The conditional entropy `H(X | 𝒢) = E[-∑_a P[X = a | 𝒢] log P[X = a | 𝒢]]` is written out in the
statement through `condLawDiscrete`, in `[0, ∞]`; no new definition. Same namespace and conventions
as the statements of `Statements/Sec09a/Information.lean` (discrete `α`; measurability of `X`,
`μ` a probability measure and `𝒜, 𝒢 ≤ mΩ` are hypotheses).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace KPZ

/-- **Information is a drop of conditional entropy.** For a discrete `X`, with
`H(X | m) = E[∑_a -q_m(a) log q_m(a)]`, `q_m(a) = P[X = a | m]`, in `[0, ∞]`:
(i) `H(X | ⊥) = Ent(X)`; (ii) for sub-σ-fields `𝒜, 𝒢`,
`H(X | 𝒢) = I(X; 𝒜 | 𝒢) + H(X | 𝒜 ∨ 𝒢)` (no subtraction, so infinite values are allowed).

Step 4 of the proof of Lemma 9.13: "Its entropy given `k` is at most `(1+δ) log T + C` …
Subtracting the resulting lower bound on conditional entropy …
gives (9.13)": (ii) with `𝒢 = ⊥` at fixed `k`, then `I ≤ Ent − H(X | 𝒜)` since `Ent < ∞`;
(i) lets `EntropyLatticeLe` bound `Ent`.
Section 9.1: the chain rule of Cover–Thomas, Chapter 2.
`Measurable X` stands before `∀ 𝒜 𝒢`. Inside `H` the binder `m` is not used as an
instance: `∫⁻ … ∂μ` and `condLawDiscrete μ` take the σ-field of `μ`. -/
def CondMutualInfoEntropySplit.Stmt : Prop :=
  ∀ (Ω : Type) [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (α : Type) [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
    (X : Ω → α), Measurable X →
    let H : MeasurableSpace Ω → ℝ≥0∞ := fun m =>
      ∫⁻ ω, (∑' a : α, ENNReal.ofReal
        (Real.negMulLog ((condLawDiscrete μ m X ω).real {a}))) ∂μ
    H ⊥ = discreteEntropy μ X ∧
    ∀ 𝒜 𝒢 : MeasurableSpace Ω, 𝒜 ≤ mΩ → 𝒢 ≤ mΩ →
      H 𝒢 = condMutualInfo μ X 𝒜 𝒢 + H (𝒜 ⊔ 𝒢)

end KPZ
