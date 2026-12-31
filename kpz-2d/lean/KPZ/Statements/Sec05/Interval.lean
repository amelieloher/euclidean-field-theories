module

public import KPZ.Statements.Sec05.Comparison
public import Mathlib.Probability.Kernel.Defs

/-!
# Definition 5.14 and Proposition 5.15, with its step (5.14)

Uses.
* (5.14): Lemma 5.12, Proposition 5.4 (`u_{DR} ≤ u`). No noise, no flow.
* Proposition 5.15: Lemma 5.2 with (5.4), (5.14), Proposition 5.13 (order `2p`),
  Proposition 5.10 (order `2p`), Corollary 5.11 (order `2p(k+1)`), stationarity.

Used by: Lemma 6.6 (Steps 1 to 4 of the proof: `n ≤ n₀` positions, `k = 0`, `p = 1`, `J = K + 1`,
index `i ≤ K`; the trial measure is expanded through `trialTest`), Lemma 6.7 (`s = 1`, degree
`k = r_i`, `p = 2`).

Polynomials in `𝗓` modulo `𝗓^{k+1}` are handled by coefficients: coefficient `c ≤ k` of
`𝖾_k(𝗓𝒴_T)` is `𝒴_T^c/c!`, and the trial tests carry a degree index `c`.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ

/-- The test `f_j(t)` of Definition 5.14, coefficient of `𝗓^c`, at `n + 2j` positions.

Definition 5.14: "For a test `f` of `n` positions let `f_0(t) = 𝒫_{s,s+t}f` and
`f_{j+1}(t) = ∫_0^t 𝒫_{s+r,s+t} 𝓘^{D_j}_{n+2j,𝗓} f_j(r) dr` (`0 ≤ t ≤ T`, `j < J`)."
`f_0` has degree `0` in `𝗓`. `𝓘^{D}` is the insertion with the multiplier `w_D` periodised
(`referenceMultiplier`, equal to `w` for `D < 2d`). The value at `j` uses only
`D_0, …, D_{j-1}`. Coefficients of degree `≤ k` depend only on coefficients of degree `≤ k`, so
`𝗓^{k+1} = 0` need not be imposed (`insertion`). -/
def trialTest (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞) (s : ℝ) (D : ℕ → ℝ) {n : ℕ}
    (f : (Fin n → Plane) → ℝ) : (j : ℕ) → ℝ → ℕ → (Fin (n + 2 * j) → Plane) → ℝ
  | 0 => fun t c => if c = 0 then freeTransfer l s (s + t) f else 0
  | j + 1 => fun t c Z => ∫ r in (0 : ℝ)..t, freeTransfer l (n := n + 2 * j + 2) (s + r) (s + t)
      (insertion (periodize l (referenceMultiplier η d v (D j)))
        (trialTest η d v l s D f j r) c) Z

/-- The integral of `f` against the trial measure `𝒯_i(h)` of Definition 5.14, coefficient of
`𝗓^c`: `∫f d𝒯_i = ∑_{j=0}^i ∫f_j(T) dm_{s+T}(h)^{⊗(n+2j)}`.

Definition 5.14: "The trial measures `𝒯_i = 𝒯_i(H_0)`, `0 ≤ i ≤ J`, are the measures on
`𝕋_l^n` with values in `ℝ[𝗓]/(𝗓^{k+1})` such that
`∫f d𝒯_i = ∑_{j=0}^i ∫f_j(T) dm_{s+T}(H_0)^{⊗(n+2j)}`."
The paper defines the measure by these integrals. Section 5 uses the integrals only, which are this
definition; that they come from a difference of two finite measures is `TrialMeasure.Stmt`.
The signed measure on `𝕋_l^n` itself, used in Section 6, is characterised by
`IsTrialCoefficient`, and `TrialCoefficientExistsUnique` says that there is exactly one. In the
paper `H_0` is continuous, `s ≥ 1`, `0 ≤ T ≤ 1`, and `D_j = trialCutoff α M j`. -/
def trialIntegral (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞) (s : ℝ) (D : ℕ → ℝ) (T : ℝ) (i c : ℕ)
    (h : Height) {n : ℕ} (f : (Fin n → Plane) → ℝ) : ℝ :=
  ∑ j ∈ Finset.range (i + 1), ∫ X, trialTest η d v l s D f j T c X
    ∂Measure.pi fun _ : Fin (n + 2 * j) => maximiser (s + T) h 0

/-- The cutoffs `D_j = e^{-α_j M}` of Definition 5.14. -/
def trialCutoff (α : ℕ → ℝ) (M : ℕ) (j : ℕ) : ℝ := Real.exp (-(α j * M))

/-- **The trial measures exist** (the content of "are the measures ... such that" in
Definition 5.14). For `0 < d`, `0 ≤ v`, `1 ≤ l < ∞`, `s > 0`, `T ≥ 0`, positive cutoffs
and each index `i` and degree `c` there are finite kernels `ν⁺, ν⁻` from heights to `(ℝ²)^n` with
`∫f d𝒯_i(h) = ∫f dν⁺(h) - ∫f dν⁻(h)` for every periodic `h` and every bounded measurable
periodic `f`.

The statement of Proposition 5.15 uses `trialIntegral` only. It needs this one for measurability
in `h`: the total variation is a countable supremum by `CountableTests` (part 1), which is about the
difference of two finite measures. Section 6 uses the trial measures as measures (Lemma 6.7). -/
def TrialMeasure.Stmt : Prop :=
  ∀ (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞), 0 < d → 0 ≤ v → 1 ≤ l → l < ⊤ →
  ∀ (s T : ℝ) (D : ℕ → ℝ), 0 < s → 0 ≤ T → (∀ j, 0 < D j) → ∀ n i c : ℕ,
    ∃ νp νm : Kernel Height (Fin n → Plane), IsFiniteKernel νp ∧ IsFiniteKernel νm ∧
      ∀ h : Height, IsPeriodic l h → ∀ f : (Fin n → Plane) → ℝ, Measurable f →
        (∃ C, ∀ X, |f X| ≤ C) → IsPeriodicTest l f →
        trialIntegral η d v l s D T i c h f = (∫ X, f X ∂νp h) - ∫ X, f X ∂νm h

/-- **Intermediate result (5.14) in the proof of Proposition 5.15** (Step 1 of the proof,
"We bound the trial kernels").

"The constants for `f_j` depend only on `J, n, k, η` and the `α_{j'}` with `j' < j`. We show, for
`0 < τ ≤ T` and `j ≤ J`, `‖f_j(τ)‖_∞ ≤ C u^j(1+M)^j`,
`‖f_j(τ)‖_* ≤ C u^j e^{A_jM}(1 + τ^{-1/2})`, where `A_0 = 0` and `A_{j+1} = 2α_j + 1` for
`j < J`, summing norms over coefficients" (for tests `|f| ≤ 1`).

Differences of form:
* The list `α` is given, and one `C` serves all `j ≤ J` (it is chosen after the `α_j`, as in Step 3
  of the proof of Proposition 5.15: "We then choose `u₀` and `C`"). The exponents `A_j` are
  explicit, so `α_j` can be chosen after `α_0, …, α_{j-1}`.
* `f` is any element of `unitTests` (bounded measurable periodic, `|f| ≤ 1`), not only smooth.
* The bound is stated for each degree `c`; `f_j` has degree at most `2j`, so the sum over the
  degrees changes `C` only.
* Added, used with Lemma 5.2 and Proposition 5.13 in Steps 2 and 3: `(τ, X) ↦ f_j(τ)(X)` is
  measurable, `f_j(τ)` is periodic and, for `τ > 0`, continuously differentiable; the first
  bound also at `τ = 0`.
* "either `s = 1`, or `l = 1` and `s ≥ 1`" as in Proposition 5.15; `0 ≤ τ ≤ 1` in place of
  `τ ≤ T ≤ 1`. -/
def TrialBounds.Stmt : Prop :=
  ∀ η : Mollifier, ∀ J n : ℕ, ∀ α : ℕ → ℝ, 3 ≤ α 0 → StrictMono α → ∃ u₀ C : ℝ, 0 < u₀ ∧
    ∀ d v : ℝ, WeakCoupling η u₀ d v → ∀ l : ℝ≥0∞, 1 ≤ l → l < ⊤ →
    ∀ M : ℕ, 1 ≤ M → ∀ s : ℝ, (s = 1 ∨ l = 1 ∧ 1 ≤ s) → ∀ f ∈ unitTests l n, ∀ j c : ℕ, j ≤ J →
      let F := fun τ : ℝ => trialTest η d v l s (trialCutoff α M) f j τ c
      let Aexp : ℝ := if j = 0 then 0 else 2 * α (j - 1) + 1
      Measurable (Function.uncurry F) ∧
      (∀ τ ∈ Set.Icc (0 : ℝ) 1, IsPeriodicTest l (F τ) ∧
        ∀ X, |F τ X| ≤ C * referenceCoupling η d v ^ j * (1 + M) ^ j) ∧
      ∀ τ ∈ Set.Ioc (0 : ℝ) 1, ContDiff ℝ 1 (F τ) ∧
        starNorm l (F τ) ≤ ENNReal.ofReal (C * referenceCoupling η d v ^ j *
          Real.exp (Aexp * M) * (1 + (Real.sqrt τ)⁻¹))

/-- **Proposition 5.15** (One interval).

"For all integers `J ≥ 1` and `n, k ≥ 0` and every `1 ≤ p < ∞` there are
`3 ≤ α_0 < … < α_{J-1}`, `u₀ > 0` and `C`, depending only on `J, n, k, p` and `η`, such that the
following holds whenever `u ≤ u₀`. Let `M ≥ 1` be an integer and `0 ≤ T ≤ 1`, and let either
`s = 1`, or `l = 1` and `s ≥ 1`. Let `m̄_t, 𝒴_t` be as in Lemma 5.2 with `S = s + T`, and `𝒯_i`
as in Definition 5.14. Then for `0 ≤ i ≤ J`
`‖ ‖E[𝖾_k(𝗓𝒴_T) m̄_T^{⊗n} | H_0] - 𝒯_i‖_TV ‖_{L^p(μ)} ≤ C(1+M)^C(u^{i+1} + u e^{-M})`."

Differences of form:
* "We sum absolute values or total variations over the coefficients" (Section 5.5): the norm is
  the sum over `c ≤ k` of the total variations of the coefficients of `𝗓^c`; coefficient `c` of
  `E[𝖾_k(𝗓𝒴_T) m̄_T^{⊗n} | H_0]` integrates `f` to `E[(𝒴_T^c/c!) ∫f dm̄_T^{⊗n} | H_0]`.
* Total variation is the supremum over `unitTests` (bounded measurable periodic `f`, `|f| ≤ 1`).
* `H_0 = h` is fixed in the inner expectation, over the noise, and has law `μ` in the outer norm.
* `(α_j)_{j<J}` is extended to a strictly increasing sequence on `ℕ`; `𝒯_i`, `i ≤ J`, uses only
  `α_0, …, α_{J-1}`.
* `u = u_R` in the weak range (`WeakCoupling η u₀ d v`); `1 ≤ l < ∞`. `m̄_T = m_s(H_T)`. -/
def OneInterval.Stmt : Prop :=
  ∀ η : Mollifier, ∀ J n k : ℕ, 1 ≤ J → ∀ p : ℝ, 1 ≤ p →
    ∃ (α : ℕ → ℝ) (u₀ C : ℝ), 3 ≤ α 0 ∧ StrictMono α ∧ 0 < u₀ ∧
    ∀ d v : ℝ, WeakCoupling η u₀ d v → ∀ l : ℝ≥0∞, 1 ≤ l → l < ⊤ →
    ∀ μ : Measure Height, IsStationaryLaw η d v l μ →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
    ∀ M : ℕ, 1 ≤ M → ∀ s T : ℝ, 0 ≤ T → T ≤ 1 → (s = 1 ∨ l = 1 ∧ 1 ≤ s) → ∀ i : ℕ, i ≤ J →
      eLpNorm (fun h : Height => ∑ c ∈ Finset.range (k + 1), ⨆ f ∈ unitTests l n,
          ‖(∫ ω, valueAlong η d v ξ (s + T) T h 0 ω ^ c / (Nat.factorial c : ℝ) *
              ∫ X, f X ∂(Measure.pi fun _ => maximiser s (flow η d v ξ 0 T h ω) 0) ∂P) -
            trialIntegral η d v l s (trialCutoff α M) T i c h f‖ₑ)
          (ENNReal.ofReal p) μ ≤
        ENNReal.ofReal (C * (1 + M) ^ C *
          (referenceCoupling η d v ^ (i + 1) + referenceCoupling η d v * Real.exp (-M)))

end KPZ
