module

public import KPZ.Statements.Sec05.Basic
public import KPZ.Defs.StationaryLaw
public import KPZ.Defs.ValueAlong
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Lemma 5.2 with (5.4), and Corollary 5.3

Used by.
* Lemma 5.2: Lemma 5.8, Corollary 5.3, Corollary 5.11, Proposition 5.15 (Step 2 of the proof),
  Lemma 6.9 (two centres: there the tool `KPZ.Foundations.ValueDriftCentres` is used directly),
  (2.6) in Section 2.
* Corollary 5.3: Proposition 5.13 (Step 1 of the proof), Theorem 6.4 (Step 1 of the proof),
  Lemma 6.9, Proposition 6.11 (Step 3 of the proof).

There is no stochastic integral, martingale or stopping time. The stochastic differentials of
Lemma 5.2 are stated through the identities between expectations at fixed times which they give;
these are what every use needs. Conditional expectations given `H_0` are expectations over the noise
at a fixed initial height `h` (`H_0` is independent of the noise after `0`; `FutureLaw`).
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ

/-- **Lemma 5.2** (The value along the flow) **with (5.4)** (Section 5.1).

"Let `S > 0`, let `H` solve (2.2) from a smooth `H_0`, and for `0 ≤ t < S` let
`m̄_t = m_{S-t}(H_t)`, `𝒴_t = F_{S-t}(H_t, 0) - F_S(H_0, 0)`, `𝓜_t = ∫_0^t ∫ m̄_r(dy) dW_r(y)`. Then
`d𝒴_t = d𝓜_t - ½|m̄_t|²_w dt`. For `n ≥ 1` and `f ∈ C^{1,2}([0, S) × 𝕋_l^n)`,
`d∫f(t) dm̄_t^{⊗n} = (∫(∂_t + 𝒟_{S-t})f(t) dm̄_t^{⊗n} + ∫𝓘_{n,0}f(t) dm̄_t^{⊗(n+2)}) dt
+ ∫f(t) ∑_i (dW_t(x_i) - d𝓜_t) dm̄_t^{⊗n}`."
"We also need the drift with a weight `e^{𝗓𝒴_t}`. For a test `g` as in the lemma and `n ≥ 0`, the
drift of `e^{𝗓𝒴_t} ∫g(t) dm̄_t^{⊗n}` is
`e^{𝗓𝒴_t}(∫(∂_t + 𝒟_{S-t})g(t) dm̄_t^{⊗n} + ∫𝓘_{n,𝗓}g(t) dm̄_t^{⊗(n+2)})`."

The statement: let `h` be an `l`-periodic height, `n ≥ 0`, `0 ≤ T < S`, `θ ∈ ℝ`; let `g, b` be
bounded measurable tests with `(∂_t + 𝒟_{S-t})g_t = -b_t` on `[0, T]` in mild form; let `G` be
`C³` with `|G^{(j)}(y)| ≤ C e^{N|y|}`, `j ≤ 3`. With `I_t = ∫_0^t |m̄_r|²_w dr` and
`K_t = e^{-θI_t}`,
`E[K_T G(𝒴_T) ∫g_T dm̄_T^{⊗n}] = G(0) ∫g_0 dm_S(h)^{⊗n} + ∫_0^T E[K_t D_t] dt`,
`D_t = -G(𝒴_t)∫b_t dm̄_t^{⊗n} + ∫𝓘 dm̄_t^{⊗(n+2)} - θ|m̄_t|²_w G(𝒴_t)∫g_t dm̄_t^{⊗n}`,
where `𝓘 = insertionJet w^l (G(𝒴_t)g_t) (G'(𝒴_t)g_t) (G''(𝒴_t)g_t)`, and both sides are integrable.

How the text is read off:
* (5.4): `θ = 0`, `G(y) = e^{𝗓y}`. Then `G^{(j)}(𝒴_t) = 𝗓^j e^{𝗓𝒴_t}`, so
  `𝓘 = e^{𝗓𝒴_t} 𝓘_{n,𝗓}g_t` (`insertionAt`).
* the second assertion of the lemma: `θ = 0`, `G = 1`: `𝓘 = 𝓘_{n,0}g_t`.
* the first assertion: `n = 0`, `g = 1`, `b = 0`, `θ = 0`:
  `E[G(𝒴_T)] = G(0) + ½∫_0^T E[(G''(𝒴_t) - G'(𝒴_t))|m̄_t|²_w] dt` for every such `G`, which is Itô's
  formula for `d𝒴 = d𝓜 - ½ d⟨𝓜⟩`, `d⟨𝓜⟩_t = |m̄_t|²_w dt`, in expectation.

Differences of form:
* Drifts are stated through expectations at fixed times; the martingale terms have mean zero and do
  not appear.
* General `G` and the killing `K_t` are additions. Proposition 5.15 uses `G(y) = y^i/i!` (the
  coefficients of `e_k(𝗓y)`), Corollary 5.11 `G(y) = y^{2q}`, Lemma 5.8 the killings
  `θ = n(n+1)/2` (the supermartingale) and `n = 0`, `θ = ν(ν+1)/2`, `G(y) = e^{-νy}`.
* Tests are bounded, measurable and satisfy the equation in mild form with the free transfer on
  `𝕋_l` (`freeTransfer`): `g_t = 𝒫_{S-T,S-t}g_T + ∫_t^T 𝒫_{S-r,S-t}b_r dr`. A test of class
  `C^{1,2}` on `[0, T]` satisfies this with `b = -(∂_t + 𝒟_{S-t})g` (Duhamel's formula: the free
  transfer solves `∂_t f = 𝒟_t f`, Section 5.1), so the statement contains the paper's. The mild
  form is what Lemma 5.8 and Proposition 5.15 supply: their tests are not known to be classical up
  to the last time without an approximation, and at `T` only bounded.
* The initial height is any continuous periodic height, not only a smooth one; parameters
  `0 < d ≤ l < ∞`, `0 ≤ v` (the paper: `0 < d ≤ 1 ≤ l`, `v > 0`, Section 5.1).
* `n ≥ 0` is allowed, as in (5.4). -/
def ValueAlongFlow.Stmt : Prop :=
  ∀ (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞), 0 < d → 0 ≤ v → ENNReal.ofReal d ≤ l → l < ⊤ →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
  ∀ h : Height, IsPeriodic l h → ∀ (n : ℕ) (S T θ : ℝ), 0 ≤ T → T < S →
  ∀ g b : ℝ → (Fin n → Plane) → ℝ, Measurable (Function.uncurry g) →
    Measurable (Function.uncurry b) →
    (∃ C : ℝ, ∀ t ∈ Set.Icc 0 T, ∀ X, |g t X| ≤ C ∧ |b t X| ≤ C) →
    (∀ t ∈ Set.Icc 0 T, IsPeriodicTest l (g t) ∧ IsPeriodicTest l (b t)) →
    (∀ t ∈ Set.Icc 0 T, ∀ Z : Fin n → Plane,
      g t Z = freeTransfer l (S - T) (S - t) (g T) Z +
        ∫ r in t..T, freeTransfer l (S - r) (S - t) (b r) Z) →
  ∀ G : ℝ → ℝ, ContDiff ℝ 3 G →
    (∃ C N : ℝ, ∀ j ≤ 3, ∀ y, |iteratedDeriv j G y| ≤ C * Real.exp (N * |y|)) →
    let Y := fun t ω => valueAlong η d v ξ S t h 0 ω
    let m := fun t ω => maximiser (S - t) (flow η d v ξ 0 t h ω) 0
    let en := fun t ω => pairing η d v l (m t ω) (m t ω)
    let K := fun t ω => Real.exp (-(θ * ∫ r in (0 : ℝ)..t, en r ω))
    let pi := fun (k : ℕ) t ω => Measure.pi fun _ : Fin k => m t ω
    let D := fun t ω =>
      -(G (Y t ω) * ∫ X, b t X ∂pi n t ω) +
        (∫ X, insertionJet (torusPotential η d v l) (fun x => G (Y t ω) * g t x)
          (fun x => deriv G (Y t ω) * g t x) (fun x => iteratedDeriv 2 G (Y t ω) * g t x) X
          ∂pi (n + 2) t ω) -
        θ * en t ω * (G (Y t ω) * ∫ X, g t X ∂pi n t ω)
    Integrable (fun ω => K T ω * (G (Y T ω) * ∫ X, g T X ∂pi n T ω)) P ∧
    Integrable (fun p : ℝ × Ω => K p.1 p.2 * D p.1 p.2) ((volume.restrict (Set.Icc 0 T)).prod P) ∧
    ∫ ω, K T ω * (G (Y T ω) * ∫ X, g T X ∂pi n T ω) ∂P =
      G 0 * ∫ X, g 0 X ∂(Measure.pi fun _ : Fin n => maximiser S h 0) +
      ∫ t in (0 : ℝ)..T, ∫ ω, K t ω * D t ω ∂P

/-- **Corollary 5.3** (The mean velocity).

"Let `H_0` be distributed by `μ`. Then for every `s > 0`
`E[|∇F_s(H_0, 0)|²] - E[|m_s|²_w] = E[⟨|∇H_0|²⟩] - w(0) ≤ 0`."

Differences of form:
* The three expectations are integrals over a stationary law `μ` (`IsStationaryLaw`): every `μ`
  with this property, and `StationaryLaw` says there is exactly one. Their integrability is part of
  the conclusion. `|∇h|` is the norm of the derivative.
* `0 < d ≤ l < ∞`, `0 ≤ v` (the paper: `0 < d ≤ 1 ≤ l`, `v > 0`). -/
def MeanVelocity.partIdentity.Stmt : Prop :=
  ∀ (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞), 0 < d → 0 ≤ v → ENNReal.ofReal d ≤ l → l < ⊤ →
  ∀ μ : Measure Height, IsStationaryLaw η d v l μ →
  ∀ s : ℝ, 0 < s →
    Integrable (fun h : Height => ‖fderiv ℝ (smoothedHeight s h) 0‖ ^ 2) μ ∧
    Integrable (fun h : Height => pairing η d v l (maximiser s h 0) (maximiser s h 0)) μ ∧
    Integrable (fun h : Height => cellMean l fun x => ‖fderiv ℝ h x‖ ^ 2) μ ∧
    (∫ h : Height, ‖fderiv ℝ (smoothedHeight s h) 0‖ ^ 2 ∂μ) -
        (∫ h : Height, pairing η d v l (maximiser s h 0) (maximiser s h 0) ∂μ) =
      (∫ h : Height, cellMean l (fun x => ‖fderiv ℝ h x‖ ^ 2) ∂μ) - pairPotential η d v 0 ∧
    (∫ h : Height, cellMean l (fun x => ‖fderiv ℝ h x‖ ^ 2) ∂μ) - pairPotential η d v 0 ≤ 0

/-- **Corollary 5.3, the velocity itself.** Let `H_0` have law `μ`, independent of the noise
after `0`. Then for `t ≥ 0` the change of the spatial average is integrable and
`E[⟨H_t⟩ - ⟨H_0⟩] = (t/2)(E[⟨|∇H_0|²⟩] - w(0))`.

The proof of Corollary 5.3 says: "The derivative of the second [`E[⟨H_t⟩]`] follows by
averaging (2.2)". Step 3 of the proof of Proposition 6.11: "Averaging (2.2) in space and
using stationarity gives `E[⟨H_t - H_0⟩] = tγ`, with `2γ = E[⟨|∇H_0|²⟩] - w(0)`". This is the step
of the proof of Corollary 5.3 that gives the corollary its name, and it is used in Section 6; hence
it is stated.

The pair `(H_0, noise)` is `(p.1, p.2)` under `μ ⊗ P`. The statement is obtained without averaging
the equation: for `S > t`, Lemma 5.2 and stationarity give
`E[⟨H_t⟩ - ⟨H_0⟩] = ½∫_{S-t}^S (E|∇F_r(H_0,0)|² - E|m_r|²_w) dr`, and the integrand is the
constant of `partIdentity`. -/
def MeanVelocity.partDrift.Stmt : Prop :=
  ∀ (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞), 0 < d → 0 ≤ v → ENNReal.ofReal d ≤ l → l < ⊤ →
  ∀ μ : Measure Height, IsStationaryLaw η d v l μ →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
  ∀ t : ℝ, 0 ≤ t →
    let Δm := fun p : Height × Ω => cellMean l (flow η d v ξ 0 t p.1 p.2) - cellMean l p.1
    Integrable Δm (μ.prod P) ∧
    ∫ p, Δm p ∂μ.prod P =
      t / 2 * ((∫ h : Height, cellMean l (fun x => ‖fderiv ℝ h x‖ ^ 2) ∂μ) - pairPotential η d v 0)

end KPZ
