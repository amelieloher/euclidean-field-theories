module

public import KPZ.Defs.Flow

/-!
# The kernel of the flow and the basic properties of the flow

Source: the proof of Proposition 5.1 (Step 1: construction of the flow, comparison, contraction,
the gradient estimate (5.2) and the bounds on higher derivatives) and Section 8.2 ((8.3),
`Π = ΠΠ`, (8.4) and its version for all initial heights).

The flow is defined by (8.4). Step 1 of Proposition 5.1 is replaced by one estimate on the
periodised kernel `torusKernel` (smooth, positive, with all moments of `sup |∂^α K|` and
`1/inf K`), from which the bounds on the flow follow for ALL initial heights at once and
uniformly in them. This is stronger than (5.2): the bound on `osc H_t` and on the
derivatives at a positive time does not depend on the initial height.

Constants depend on `η, d, l` and the named parameters, uniformly in `0 ≤ v ≤ V`: Proposition
5.1 asks for bounds "uniformly in `0 < v ≤ 1` for fixed `d, l, p, j`", so the order
`η, d, l; j, τ₀, V; ∃ C; v` departs from the convention that constants do not depend on `d, l`,
exactly as the paper does at fixed parameters.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.Foundations

/-- **The periodised kernel of the flow is smooth and positive, with moments.**
For `0 < d ≤ l < ∞`, `j ∈ ℕ`, `τ₀ > 0`, `V ≥ 0` there are constants `C p` such that for
`0 ≤ v ≤ V`, every regular white noise and every interval `[s, t]` of length in `[τ₀, 1]`:
there are a jointly measurable random field `K` on `ℝ² × ℝ²` and a random variable `A ≥ 1`,
measurable for the noise in `[s, t]`, with `E[A^p] ≤ C p` for all `p ∈ ℕ`, such that for each
`z = (x, y)`, almost surely, `∑_{β ∈ lℤ²} Π^{[s,t]}_{s,t}(x + β, y) = K(z)`; and almost surely
`K` is `C^∞`, `K ≥ 1/A` and `‖D^i K‖ ≤ A` for `i ≤ j`, everywhere.

Not a statement of the paper: it replaces Step 1 of the proof of Proposition 5.1 (linear
parabolic theory, the gradient estimate and the bootstrap) for the flow defined by (8.4).
Periodicity of `K` in `x` and in `y` follows from that of `torusKernel` (the noise is periodic in
space). For `v = 0`, `K = p^l_{t-s}`. Used in `FlowBasic`, `FlowSmoothing`, `FlowMass`. -/
def KernelBound.Stmt : Prop :=
  ∀ (η : Mollifier) (d : ℝ) (l : ℝ≥0∞), 0 < d → ENNReal.ofReal d ≤ l → l < ⊤ →
  ∀ (j : ℕ) (τ₀ V : ℝ), 0 < τ₀ → ∃ C : ℕ → ℝ, ∀ v : ℝ, 0 ≤ v → v ≤ V →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
  ∀ s t : ℝ, τ₀ ≤ t - s → t - s ≤ 1 →
  ∃ (K : Ω → Plane × Plane → ℝ) (A : Ω → ℝ),
    Measurable (Function.uncurry K) ∧
    Measurable[noiseSigma ξ (Set.Icc s t ×ˢ Set.univ)] A ∧ (∀ ω, 1 ≤ A ω) ∧
    (∀ p : ℕ, ∫⁻ ω, ENNReal.ofReal (A ω) ^ p ∂P ≤ ENNReal.ofReal (C p)) ∧
    (∀ z, ∀ᵐ ω ∂P, torusKernel η d v ξ s t z ω = ENNReal.ofReal (K ω z)) ∧
    ∀ᵐ ω ∂P, ContDiff ℝ (⊤ : ℕ∞) (K ω) ∧
      ∀ z, (A ω)⁻¹ ≤ K ω z ∧ ∀ i ≤ j, ‖iteratedFDeriv ℝ i (K ω) z‖ ≤ A ω

/-- **Basic properties of the flow.** For `s ≤ t`:
1. `(h, ω) ↦ flow s t h ω` is measurable;
2. it is adapted, jointly in time: there is a function `Ψ(r, h, ω)`, measurable for the Borel sets
   of times and heights times the noise in `[s, t] × 𝕋_l`, such that for each `r ∈ [s, t]`, almost
   surely, `flow s r h ω = Ψ(r, h, ω)` for all periodic `h` at once;
3. almost surely, for all periodic `h`: the flow is periodic, commutes with adding constants, and
   is order preserving (`h' ≤ h + c ⇒ H'_t ≤ H_t + c`; hence `sup |H_t - H'_t| ≤ sup |h - h'|`);
4. for each `y`, almost surely, for all periodic `h`, `flow s t h ω y` is (8.4) at `y`;
5. for `t ≤ r`, almost surely, for all periodic `h`, `flow t r ∘ flow s t = flow s r`;
6. for `s < t` (any length), the periodised kernel has a jointly measurable version `K`, almost
   surely continuous and positive, with `e^{H_t(y)} = ∫_{𝕋_l} K(x, y) e^{h(x)} dx` for ALL periodic
   `h` and ALL `y`, almost surely.

Sources: Proposition 5.1 ("From every continuous initial height, (2.2) has a unique solution"),
Step 1 of its proof ("It lies between `e^{inf h - t‖U‖}` and `e^{sup h + t‖U‖}` by comparison ...
contraction of heights in supremum norm"), and Section 8.2 (`Π^I_{s,t} = Π^I_{s,r} Π^I_{r,t}`;
(8.4) "for almost every `y`"; "(8.4) for a countable dense family of initial heights gives a
version that holds simultaneously for all continuous ones").

Differences: (8.4) holds for each `y` almost surely (the paper: almost surely for almost every `y`;
the flow is the continuous version). Item 2 is the precise form of "the flow on `[s,t]` is a
function of `H_s` and the noise on `[s,t]`" (Step 2 of the proof of Proposition 5.1: "`J_{r,t}` is
Markov"; Section 7.1). It is stated jointly in `h` so that independent initial heights can be
integrated out (`Freezing`: an identity that holds almost surely for each fixed `h` holds almost
surely at an independent random height), and jointly in `r` so that this applies to time integrals
along the flow (`FlowWeak`, `FlowMild`, `FlowSolves`). -/
def FlowBasic.Stmt : Prop :=
  ∀ (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞), 0 < d → 0 ≤ v → ENNReal.ofReal d ≤ l → l < ⊤ →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
  ∀ s t : ℝ, s ≤ t →
    Measurable (fun p : Height × Ω => flow η d v ξ s t p.1 p.2) ∧
    (∃ Ψ : (ℝ × Height) × Ω → Height,
      Measurable[(inferInstance : MeasurableSpace (ℝ × Height)).prod
        (noiseSigma ξ (Set.Icc s t ×ˢ Set.univ))] Ψ ∧
      ∀ r ∈ Set.Icc s t, ∀ᵐ ω ∂P, ∀ h : Height, IsPeriodic l h →
        flow η d v ξ s r h ω = Ψ ((r, h), ω)) ∧
    (∀ᵐ ω ∂P, ∀ h : Height, IsPeriodic l h →
      IsPeriodic l (flow η d v ξ s t h ω) ∧
      (∀ c : ℝ, flow η d v ξ s t (h + ContinuousMap.const Plane c) ω =
        flow η d v ξ s t h ω + ContinuousMap.const Plane c) ∧
      (∀ (h' : Height) (c : ℝ), IsPeriodic l h' → (∀ x, h' x ≤ h x + c) →
        ∀ x, flow η d v ξ s t h' ω x ≤ flow η d v ξ s t h ω x + c)) ∧
    (∀ y : Plane, ∀ᵐ ω ∂P, ∀ h : Height, IsPeriodic l h →
      flow η d v ξ s t h ω y = evolve η d v ξ s t h ω y) ∧
    (∀ r : ℝ, t ≤ r → ∀ᵐ ω ∂P, ∀ h : Height, IsPeriodic l h →
      flow η d v ξ t r (flow η d v ξ s t h ω) ω = flow η d v ξ s r h ω) ∧
    (s < t → ∃ K : Ω → Plane × Plane → ℝ, Measurable (Function.uncurry K) ∧
      (∀ z, ∀ᵐ ω ∂P, torusKernel η d v ξ s t z ω = ENNReal.ofReal (K ω z)) ∧
      ∀ᵐ ω ∂P, Continuous (K ω) ∧ (∀ z, 0 < K ω z) ∧
        ∀ h : Height, IsPeriodic l h → ∀ y : Plane,
          Real.exp (flow η d v ξ s t h ω y) = ∫ x in cell l, K ω (x, y) * Real.exp (h x))

/-- **Smoothing, oscillation and contraction over one interval.** For `0 < d ≤ l < ∞`,
`j ∈ ℕ`, `τ₀ > 0`, `V ≥ 0` there are constants `C p` and `q < 1` such that for `0 ≤ v ≤ V`, every
regular white noise and every interval `[s, t]` of length in `[τ₀, 1]` there are random variables
`A` and `κ ∈ [0, 1]`, measurable for the noise in `[s, t]`, with `E[e^{pA}] ≤ C p` (`p ∈ ℕ`) and
`E[κ] ≤ q`, such that almost surely, for ALL periodic `h, h'`: `osc H_t ≤ A`, `|H_t(x) - h(x)| ≤
osc h + A`, `H_t` is `C^∞` with `‖D^i H_t‖ ≤ e^A` for `1 ≤ i ≤ j`, and `osc(H_t - H'_t) ≤ κ osc(h
- h')` (`H_t = flow s t h`, `H'_t = flow s t h'`).

Sources: Proposition 5.1 ("smooth in space at positive times"), Step 1 of its proof (comparison,
contraction, (5.2), higher derivatives), and Step 3 (`E_h[e^{p osc H_1}] ≤ C_p e^{p osc h/2}`; the
strong maximum principle: `osc δ_1 < osc δ_0`). Stronger than the paper: the bounds at time `t`
hold for every initial height, uniformly (no `(1 + osc h)^{1/2}`), and the strict contraction is
quantitative. The second bound controls the full height, not only modulo constants (the proof of
Corollary 5.3 and Step 3 of the proof of Proposition 6.11, `E⟨H_t⟩`; the proof of Proposition 7.6,
"`I_t` is square integrable"). Longer intervals are obtained by composition (`FlowBasic`, 5).
Used in `StationaryPullback`, `StationaryLaw`, `StationaryMoments`, `FlowWeak`, `FlowSolves` and
Corollary 5.3. -/
def FlowSmoothing.Stmt : Prop :=
  ∀ (η : Mollifier) (d : ℝ) (l : ℝ≥0∞), 0 < d → ENNReal.ofReal d ≤ l → l < ⊤ →
  ∀ (j : ℕ) (τ₀ V : ℝ), 0 < τ₀ → ∃ (C : ℕ → ℝ) (q : ℝ), q < 1 ∧ ∀ v : ℝ, 0 ≤ v → v ≤ V →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
  ∀ s t : ℝ, τ₀ ≤ t - s → t - s ≤ 1 →
  ∃ A κ : Ω → ℝ, Measurable[noiseSigma ξ (Set.Icc s t ×ˢ Set.univ)] A ∧
    Measurable[noiseSigma ξ (Set.Icc s t ×ˢ Set.univ)] κ ∧ (∀ ω, κ ω ∈ Set.Icc 0 1) ∧
    (∫ ω, κ ω ∂P) ≤ q ∧
    (∀ p : ℕ, ∫⁻ ω, ENNReal.ofReal (Real.exp (p * A ω)) ∂P ≤ ENNReal.ofReal (C p)) ∧
    ∀ᵐ ω ∂P, ∀ h : Height, IsPeriodic l h →
      osc (flow η d v ξ s t h ω) ≤ A ω ∧ (∀ x, |flow η d v ξ s t h ω x - h x| ≤ osc h + A ω) ∧
      ContDiff ℝ (⊤ : ℕ∞) (flow η d v ξ s t h ω) ∧
      (∀ i : ℕ, 1 ≤ i → i ≤ j → ∀ x,
        ‖iteratedFDeriv ℝ i (flow η d v ξ s t h ω) x‖ ≤ Real.exp (A ω)) ∧
      ∀ h' : Height, IsPeriodic l h' →
        osc (flow η d v ξ s t h ω - flow η d v ξ s t h' ω) ≤ κ ω * osc (h - h')

end KPZ.Foundations
