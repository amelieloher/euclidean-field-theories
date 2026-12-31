module

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.InformationTheory.KullbackLeibler.Basic

/-!
# Normal scores and exponential tails: Lemma 9.1 and Lemma 9.2

Both lemmas are statements about one real random variable on an arbitrary probability space. The
paper's "function of the noise" (Lemma 9.2) and "law of the noise" (Lemma 9.2) are a
measurable `Y : Ω → ℝ` and a probability measure `P'` on the same `Ω`; this covers the paper's
case and is more general.

`𝒩` is `cdf (gaussianReal 0 1)` and `N̄ = 1 - 𝒩`. The normal score
of `Y` being finite and concave is stated as "`P[Y ≤ ·] = 𝒩 ∘ g` with `g : ℝ → ℝ` concave"
(then `g = 𝒩⁻¹ ∘ P[Y ≤ ·]`). The value `𝒩⁻¹(1-p)` in Lemma 9.1(a) is replaced by every `u`
with `𝒩(u) ≥ 1 - p`: since `N̄` is decreasing and `(z-x)/(y-x) > 0`, the bound for all such `u` is
equivalent to the bound at `u = 𝒩⁻¹(1-p)`, and it avoids defining `𝒩⁻¹`.

A median of `Y` is any `m` with `P[Y ≤ m] ≥ 1/2` and `P[Y ≥ m] ≥ 1/2` (for the continuous laws of
Lemma 9.1 it is unique). "`E` an independent exponential variable of mean one" is the second
coordinate of `Ω × ℝ` under `P ⊗ Exp(1)` (Mathlib's `expMeasure 1`), and "`f(x) = -log P[Y + E ≥ x]`
is convex" is stated as the concavity of `z ↦ log (P ⊗ Exp(1))[Y + E ≥ z]`, in the form of the
first conclusion of `ConcavityTails.partHeight` (Section 8), which supplies it for two-ended
heights. The probability is positive since `E` is unbounded, so the logarithm is not junk.

Each lemma has two parts that are used separately; they are split into `.partA` and `.partB`
(the paper's (a) and (b)).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace KPZ

/-- **Lemma 9.1(a)** (Normal scores).

"Let `Y` be a real random variable such that `q = 𝒩⁻¹ ∘ P[Y ≤ ·]` is finite and concave on `ℝ`, and
let `m` be its median. (a) If `m ≤ x < y ≤ z`, `0 < p < 1` and `P[Y > y] ≥ p`, then
`P[Y > z] ≥ N̄(𝒩⁻¹(1-p)(z-x)/(y-x))`."

Differences of form: the normal score is `g` with `P[Y ≤ ·] = 𝒩 ∘ g`; `𝒩⁻¹(1-p)` is
replaced by any `u` with `𝒩(u) ≥ 1 - p` (equivalent, see the module docstring); `m` is any median;
`Y` is measurable (a random variable). -/
def NormalScore.partA.Stmt : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → ℝ),
    Measurable Y →
  ∀ g : ℝ → ℝ, ConcaveOn ℝ Set.univ g →
    (∀ x, P.real {ω | Y ω ≤ x} = cdf (gaussianReal 0 1) (g x)) →
  ∀ m : ℝ, 1 / 2 ≤ P.real {ω | Y ω ≤ m} → 1 / 2 ≤ P.real {ω | m ≤ Y ω} →
  ∀ x y z p : ℝ, m ≤ x → x < y → y ≤ z → 0 < p → p < 1 → p ≤ P.real {ω | y < Y ω} →
  ∀ u : ℝ, 1 - p ≤ cdf (gaussianReal 0 1) u →
    1 - cdf (gaussianReal 0 1) (u * (z - x) / (y - x)) ≤ P.real {ω | z < Y ω}

/-- **Lemma 9.1(b)** (Normal scores).

"(b) If `B > 0`, `Q ≥ 4` and `P[Y > m + B] ≤ e^{-Q}`, then `P[Y ≤ m - zB] ≤ e^{-Qz²/2}` for `z ≥ 0`
and `P[Y > m + zB] ≤ e^{-Qz²/2}` for `0 ≤ z ≤ 1`."

Same setting and differences of form as part (a). -/
def NormalScore.partB.Stmt : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → ℝ),
    Measurable Y →
  ∀ g : ℝ → ℝ, ConcaveOn ℝ Set.univ g →
    (∀ x, P.real {ω | Y ω ≤ x} = cdf (gaussianReal 0 1) (g x)) →
  ∀ m : ℝ, 1 / 2 ≤ P.real {ω | Y ω ≤ m} → 1 / 2 ≤ P.real {ω | m ≤ Y ω} →
  ∀ B Q : ℝ, 0 < B → 4 ≤ Q → P.real {ω | m + B < Y ω} ≤ Real.exp (-Q) →
    (∀ z : ℝ, 0 ≤ z → P.real {ω | Y ω ≤ m - z * B} ≤ Real.exp (-(Q * z ^ 2) / 2)) ∧
    ∀ z : ℝ, 0 ≤ z → z ≤ 1 → P.real {ω | m + z * B < Y ω} ≤ Real.exp (-(Q * z ^ 2) / 2)

/-- **Lemma 9.2(a)** (Exponential tails).

"Let `Y` be a real function of the noise with median `m`, let `E` be an independent exponential
variable of mean one, and suppose that `f(x) = -log P[Y + E ≥ x]` is convex. (a) If `P'` is a law
of the noise with `KL(P' ‖ P) ≤ J` and `E'[|Y|] < ∞`, then for `0 < λ < 1` and `y < x ≤ E'[Y] + 1`
`P[Y ≥ y] ≥ exp(-(J - log(1-λ))/λ) - e^{-(x-y)}`."

Differences of form: `Y` is a measurable function on any probability space and `P'` any probability
measure on it (see the module docstring); `E` and the convexity of `f` as in the module docstring;
the median is not used in (a). Added hypothesis `0 ≤ J`, automatic since `J` bounds a relative
entropy (without it the claim fails for `P' = P` and `J < 0`). `λ` is `lam`. -/
def ExponentialTail.partA.Stmt : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → ℝ),
    Measurable Y →
    ConcaveOn ℝ Set.univ
      (fun z => Real.log ((P.prod (expMeasure 1)) {q | z ≤ Y q.1 + q.2}).toReal) →
  ∀ (P' : Measure Ω) [IsProbabilityMeasure P'] (J : ℝ), 0 ≤ J → klDiv P' P ≤ ENNReal.ofReal J →
    Integrable Y P' →
  ∀ lam : ℝ, 0 < lam → lam < 1 → ∀ x y : ℝ, y < x → x ≤ (∫ ω, Y ω ∂P') + 1 →
    Real.exp (-((J - Real.log (1 - lam)) / lam)) - Real.exp (-(x - y)) ≤
      P.real {ω | y ≤ Y ω}

/-- **Lemma 9.2(b)** (Exponential tails).

"(b) If `B > 0`, `Q ≥ 4 log 2` and `P[Y > m + B] ≤ e^{-Q}`, then `P[Y ≥ m + z(B+Q)] ≤ e^{-zQ/2}`
for `z ≥ 1`."

Same setting and differences of form as part (a); `m` is any median of `Y`. -/
def ExponentialTail.partB.Stmt : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → ℝ),
    Measurable Y →
    ConcaveOn ℝ Set.univ
      (fun z => Real.log ((P.prod (expMeasure 1)) {q | z ≤ Y q.1 + q.2}).toReal) →
  ∀ m : ℝ, 1 / 2 ≤ P.real {ω | Y ω ≤ m} → 1 / 2 ≤ P.real {ω | m ≤ Y ω} →
  ∀ B Q : ℝ, 0 < B → 4 * Real.log 2 ≤ Q → P.real {ω | m + B < Y ω} ≤ Real.exp (-Q) →
  ∀ z : ℝ, 1 ≤ z → P.real {ω | m + z * (B + Q) ≤ Y ω} ≤ Real.exp (-(z * Q) / 2)

end KPZ
