module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Entropy and conditional mutual information of discrete variables

Section 9.1: "We write `I(X; X' | X'')` for the mutual information of `X` and `X'` given
`X''`, averaged over `X''`, `Ent` for the entropy of a discrete variable and `KL` for the relative
entropy, all with natural logarithms."

In every use the first argument `X` is a discrete variable (square indices `[Y_r]_i ∈ ℤ²` and
tuples of them), while `X'` and `X''` are the white noise on time intervals, which are σ-fields
(`noiseSigma`) rather than variables with values in a standard Borel space. So the conditional
mutual information is defined for a discrete variable `X` and two σ-fields `𝒜` (the role of `X'`)
and `𝒢` (the role of `X''`):
`I(X; 𝒜 | 𝒢) = E[KL(P[X ∈ · | 𝒜 ∨ 𝒢] ‖ P[X ∈ · | 𝒢])]`,
with the conditional laws of `X` built from Mathlib's conditional expectations of the indicators
`1_{X = a}` and the relative entropy Mathlib's `klDiv`. For discrete `X` this is the standard
conditional mutual information, averaged over `𝒢` (Cover–Thomas, Chapter 2); when finite it is
`H(X | 𝒢) - H(X | 𝒜 ∨ 𝒢)`. Unconditional mutual information is the case `𝒢 = ⊥`.

The facts used in the paper (chain rule, data processing, (9.2), entropy of points of `ℤ²`)
are the background statements of `Sec09a/Information.lean`.

The classes `MeasurableSpace α`, `Countable α` and `MeasurableSingletonClass α` stand in the header
of each definition, not in a `variable`: the bodies do not use all of them, and Lean leaves out a
`variable` instance that is not used.
-/

@[expose] public noncomputable section

open MeasureTheory InformationTheory
open scoped ENNReal

namespace KPZ

variable {Ω α : Type*} {mΩ : MeasurableSpace Ω}

/-- The conditional law `P[X ∈ · | 𝒢](ω)` of a discrete variable `X`, as the measure
`∑_a P[X = a | 𝒢](ω) δ_a` on `α`, with `P[X = a | 𝒢] = E[1_{X = a} | 𝒢]` Mathlib's conditional
expectation.

The variable is discrete: `α` is countable with measurable singletons (on a
non-discrete `α` the formula is not the conditional law, e.g. it is `0` for `X` uniform on
`[0,1]`). The formula is the conditional law only when moreover `X` is measurable, `μ` is a
probability measure and `𝒢 ≤ mΩ`; these are hypotheses of the statements that use it, not
arguments of the definition. Then it is a probability measure for almost every `ω`, and it has
the integral identity of a conditional law on `𝒢`-events (background statement
`CondLawDiscreteCharacterization` of `Sec09a/Information.lean`); its values off a null set do not
affect `condMutualInfo`. -/
def condLawDiscrete [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
    (μ : Measure Ω) (𝒢 : MeasurableSpace Ω) (X : Ω → α) (ω : Ω) : Measure α :=
  Measure.sum fun a : α =>
    ENNReal.ofReal (condExp 𝒢 μ ((X ⁻¹' {a}).indicator fun _ => (1 : ℝ)) ω) • Measure.dirac a

/-- The conditional mutual information `I(X; 𝒜 | 𝒢)` of a discrete variable `X` and a σ-field
`𝒜` given a σ-field `𝒢`, averaged over `𝒢`, with natural logarithms, in `[0, ∞]`:
`I(X; 𝒜 | 𝒢) = E[KL(P[X ∈ · | 𝒜 ∨ 𝒢] ‖ P[X ∈ · | 𝒢])]`.

Section 9.1. The mutual information `I(X; 𝒜)` is `condMutualInfo μ X 𝒜 ⊥`. As for
`condLawDiscrete`, `α` is discrete, and measurability of `X`, `μ` a probability measure and
`𝒜, 𝒢 ≤ mΩ` are hypotheses of the statements that use it. -/
def condMutualInfo [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
    (μ : Measure Ω) (X : Ω → α) (𝒜 𝒢 : MeasurableSpace Ω) : ℝ≥0∞ :=
  ∫⁻ ω, klDiv (condLawDiscrete μ (𝒜 ⊔ 𝒢) X ω) (condLawDiscrete μ 𝒢 X ω) ∂μ

/-- The entropy `Ent(X) = -∑_a P[X = a] log P[X = a]` of a discrete variable, with natural
logarithms, in `[0, ∞]`.

Section 9.1. `α` is discrete; measurability of `X` and `μ` a probability measure
are hypotheses of the statements that use it. -/
def discreteEntropy [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
    (μ : Measure Ω) (X : Ω → α) : ℝ≥0∞ :=
  ∑' a : α, ENNReal.ofReal (Real.negMulLog (μ.real (X ⁻¹' {a})))

end KPZ
