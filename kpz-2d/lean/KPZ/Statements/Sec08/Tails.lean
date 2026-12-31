module

public import KPZ.Defs.Growth
public import KPZ.Statements.PathMass
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Exponential

/-!
# Lemma 8.2 and Lemma 8.3: concavity, tails and the sampled path

Lemma 8.2 has two parts that are used separately, so it is split:
* `ConcavityTails.partMax`: maxima of log masses of deterministic laws (used in Step 1 of the
  proof of Lemma 8.4 and in Section 9.1);
* `ConcavityTails.partHeight`: the two-ended height (used in Lemma 8.3, Lemma 8.6 and
  Sections 9 to 11).

Neither lemma uses the window (8.1) (Section 8.4: "Two concavity properties give
tails on the scale `A^l(t-s)` without the restriction (8.1)"); the hypotheses are the
standing ones, `d, v > 0` and `d ≤ l` (Section 8.1).

All statements assume a regular white noise (`IsRegularWhiteNoise`): the masses here are of
deterministic laws, whose laws do not depend on the version of the noise, but the proofs condition
on the noise in a region and sample paths, and Sections 8 and 9 assume regular noise uniformly.
Every white noise has a regular version (`Foundations.RegularVersion`), so the statements lose
nothing.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace

namespace KPZ

/-- **Lemma 8.2, first part.**

"For `1 ≤ i ≤ n` let `α_i ∈ ℝ` and let `M_i` be the mass of a deterministic probability measure on a
time interval that its active set meets in positive length. Then `max_i(log M_i + α_i)` is
integrable, its median is at most its mean, and `𝒩⁻¹` of its distribution function is concave on
`ℝ`."

Differences of form:
* The masses are masses `lawMass` of arbitrary probability laws `μ_i` on paths: "The mixture of
  bridges may be replaced by any law on Hölder paths" (Section 8.2). A deterministic endpoint law
  `ν` is `μ = bridges mixed by ν`; a mass with a path factor `G` and `0 < m = ∫ E^{x,y}[G] ν < ∞`
  is `m` times the mass of the normalised law `m⁻¹ G · (bridges mixed by ν)`
  (`pathMass_const_eq_lawMass`), and `log m` goes into `α_i`. This covers the restricted masses
  and the path laws to which Lemma 8.4 applies this part conditionally (Step 1 of the proof of
  Lemma 8.4, Step 3 of the proof of Lemma 8.5).
* The active set is any measurable `I_i` (only `I_i ∩ [s_i, t_i]` enters).
* "its median is at most its mean": `P[V ≤ E V] ≥ 1/2`. Since the distribution function is
  continuous and strictly increasing (it is `Φ ∘ g` with `g` concave, finite and unbounded), the
  median `m` is unique and `m ≤ E V` is equivalent.
* "`𝒩⁻¹` of its distribution function is concave on `ℝ`": the distribution function is `Φ ∘ g`
  with `g : ℝ → ℝ` concave, `Φ` the standard normal distribution function. In particular the
  normal score is finite.
* `log M_i` is `Real.log` of `toReal` of the `[0,∞]`-valued mass; the mass is almost surely
  positive and finite (mean one), so this is the paper's `log M_i` almost surely. -/
def ConcavityTails.partMax.Stmt : Prop :=
  ∀ (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞), 0 < d → 0 < v → ENNReal.ofReal d ≤ l →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
    ∀ n : ℕ, 0 < n → ∀ (α : Fin n → ℝ) (I : Fin n → Set ℝ) (s t : Fin n → ℝ)
      (μ : Fin n → Measure Path),
      (∀ i, s i < t i) → (∀ i, MeasurableSet (I i)) →
      (∀ i, 0 < volume (I i ∩ Set.Icc (s i) (t i))) →
      (∀ i, IsProbabilityMeasure (μ i)) →
      let V : Ω → ℝ := fun ω => ⨆ i,
        (Real.log (lawMass η d v ξ (I i) (s i) (t i) (μ i) ω).toReal + α i)
      Integrable V P ∧
      (1 / 2 : ℝ≥0∞) ≤ P {ω | V ω ≤ ∫ ω', V ω' ∂P} ∧
      ∃ g : ℝ → ℝ, ConcaveOn ℝ Set.univ g ∧
        ∀ z : ℝ, (P {ω | V ω ≤ z}).toReal = cdf (gaussianReal 0 1) (g z)

/-- **Lemma 8.2, second part.**

"Let `t ≥ s + 2`, `𝔉 = 𝔉^l_{s,t}(x,y)` and `A = A^l(t-s)`, and let `E` be an independent
exponential variable of mean one. Then `z ↦ log P[𝔉 + E ≥ z]` is concave, and with absolute
constants `C, c > 0`
`E[e^{c|𝔉 - E𝔉|/A}] ≤ C`, `A ≤ C(1 + E|𝔉 - E𝔉|)`, `P[𝔉 ∈ J] ≤ C(1 + |J|)/A` for every
interval `J`."

Differences of form:
* The absolute constants come first, before `η`.
* The independent exponential is the second coordinate of `Ω × ℝ` under `P ⊗ Exp(1)`.
* The exponential moment is a lower Lebesgue integral (no integrability side condition); `E𝔉` and
  `E|𝔉 - E𝔉|` are Bochner integrals of an integrable variable (`Foundations.TwoEndedIntegrable`).
* "every interval `J`": closed intervals `[a, b]`; every bounded interval lies in a closed one of
  the same length, and for unbounded `J` the bound is empty.
* `A = twoEndedGrowthSize … (t - s)`, the standard deviation at `(0, t-s, 0, 0)`; it is the
  standard deviation of `𝔉^l_{s,t}(x,y)` by `Foundations.TwoEndedInvariance`. -/
def ConcavityTails.partHeight.Stmt : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
  ∀ (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞), 0 < d → 0 < v → ENNReal.ofReal d ≤ l →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
    ∀ s t : ℝ, s + 2 ≤ t → ∀ x y : Plane,
      let F : Ω → ℝ := twoEndedHeight η d v ξ s t x y
      let A : ℝ := twoEndedGrowthSize η d v P ξ (t - s)
      ConcaveOn ℝ Set.univ
          (fun z => Real.log ((P.prod (expMeasure 1)) {p | z ≤ F p.1 + p.2}).toReal) ∧
      (∫⁻ ω, ENNReal.ofReal (Real.exp (c * |F ω - (∫ ω', F ω' ∂P)| / A)) ∂P) ≤
        ENNReal.ofReal C ∧
      A ≤ C * (1 + ∫ ω, |F ω - (∫ ω', F ω' ∂P)| ∂P) ∧
      ∀ a b : ℝ, P {ω | F ω ∈ Set.Icc a b} ≤ ENNReal.ofReal (C * (1 + (b - a)) / A)

/-- **Lemma 8.3** (The sampled path).

"Let `t ≥ s + 2` and `x, y ∈ ℝ²`, let `Y` be the sampled path of `𝔉^l_{s,t}(x,y)`, and let
`A = A^l(t-s)`. If `f` is affine in finitely many positions, with mean zero and variance one under
`P^{x,y}_{s,t}`, then with absolute constants `C, c > 0`, for `z ≥ 0`,
`P_*[|f(Y)| > z√A] ≤ Ce^{-cz²}`,
`P_*[sup_{s≤r≤t} |Y_r - x - (r-s)/(t-s)(y-x)| > z√((t-s)A)] ≤ Ce^{-cz²}`."

Differences of form:
* The absolute constants come first, before `η`.
* `P_*` is `sampledLaw` for the active set `[s+1, t-1]` and the endpoint law `δ_{(x,y)}`
  (Definition 8.1), a measure on `Ω × Path`; `Y` is the second coordinate.
* "affine in finitely many positions": `f(X) = c₀ + ∑_k ⟨a_k, X(r_k)⟩` for finitely many times
  `r_k` (any times: outside `[s,t]` the bridge is stopped at its ends, so such terms are constants);
  "mean zero and variance one" are `∫ f = 0` and `∫ f² = 1` under the bridge.
* The supremum over `[s,t]` of the continuous displacement exceeds the threshold iff some time
  does; the event is written with `∃ r ∈ [s,t]`. -/
def SampledPathTails.Stmt : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
  ∀ (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞), 0 < d → 0 < v → ENNReal.ofReal d ≤ l →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
    ∀ s t : ℝ, s + 2 ≤ t → ∀ x y : Plane,
      let A : ℝ := twoEndedGrowthSize η d v P ξ (t - s)
      let Pstar : Measure (Ω × Path) := sampledLaw η d v P ξ (Set.Icc (s + 1) (t - 1)) s t
        (Kernel.const Ω (Measure.dirac (x, y)))
      (∀ (n : ℕ) (r : Fin n → ℝ) (a : Fin n → Plane) (c₀ : ℝ),
        (∫ X, (c₀ + ∑ k, ⟪a k, X (r k)⟫_ℝ) ∂bridge s t x y) = 0 →
        (∫ X, (c₀ + ∑ k, ⟪a k, X (r k)⟫_ℝ) ^ 2 ∂bridge s t x y) = 1 →
        ∀ z : ℝ, 0 ≤ z →
          Pstar {p | z * Real.sqrt A < |c₀ + ∑ k, ⟪a k, p.2 (r k)⟫_ℝ|} ≤
            ENNReal.ofReal (C * Real.exp (-c * z ^ 2))) ∧
      ∀ z : ℝ, 0 ≤ z →
        Pstar {p | ∃ r ∈ Set.Icc s t, z * Real.sqrt ((t - s) * A) <
            ‖p.2 r - x - ((r - s) / (t - s)) • (y - x)‖} ≤
          ENNReal.ofReal (C * Real.exp (-c * z ^ 2))

end KPZ
