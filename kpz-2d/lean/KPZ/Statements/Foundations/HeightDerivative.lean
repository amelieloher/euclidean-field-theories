module

public import KPZ.Defs.HelfferSjostrand
public import Mathlib.Analysis.Normed.Operator.NormedSpace

/-!
# The flow from a smooth start, and its derivative in the initial height

Background for the Helffer–Sjöstrand equations (2.4) and (2.5); none of these is a statement of the
paper.

* `SmoothStart`: moments of all spatial derivatives of `H_t`, uniformly down to time zero, if the
  initial height is smooth (end of Step 1 of the proof of Proposition 5.1), and continuity at time
  zero.
* `FlowTangent`: the derivative `J_{s,t}` of `H_t` in the height at time `s` (Step 2 of that proof).
* `SemigroupDerivative`: `n_t(h) = E_h[J_{0,t}^T DΦ(H_t)]`, its Markov property and its continuity.

The tangent flow is computed from the flow itself: if `a + c > 0`, then
`J_{s,t} a + c = exp(H_t(h + log(a + c)) - H_t(h))`, since `e^{H_t}` is linear in `e^{h}`.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace KPZ.Foundations

variable (η : Mollifier) (d v : ℝ) {l : ℝ≥0∞} {Ω : Type*} [MeasurableSpace Ω]

/-- `J_{s,t}(h)`: the derivative at `h` of `g ↦ flow s t g` on `C(𝕋_l)`. -/
def flowTangent (ξ : NoiseSpace l → Ω → ℝ) (s t : ℝ) (h : Height) (ω : Ω) :
    PeriodicHeight l →L[ℝ] PeriodicHeight l :=
  fderiv ℝ (fun g : PeriodicHeight l => toPeriodic l (flow η d v ξ s t g.1.toContinuousMap ω))
    (toPeriodic l h)

/-- **The flow down to time zero.** Let `0 < d ≤ l < ∞`, `v ≥ 0`, `T ≥ 0` and `p ∈ ℕ`.
1. For a smooth periodic `h` and every `j` there is `C` with `E[sup_x |D^j H_t(x)|^p] ≤ C` for all
   `t ∈ [0, T]`, and `E[sup_x |D^j(H_t - h)(x)|^p] → 0` as `t ↓ 0` if `p ≥ 1`; here
   `H_t = flow 0 t h`.
2. For every periodic `h` there is `C` with `E[sup_x |H_t(x)|^p] ≤ C` for all `t ∈ [0, T]`, and
   `E[sup_x |H_t(x) - h(x)|^p] → 0` as `t ↓ 0` if `p ≥ 1`. -/
def SmoothStart.Stmt : Prop :=
  ∀ (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞), 0 < d → 0 ≤ v → ENNReal.ofReal d ≤ l → l < ⊤ →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
  ∀ h : Height, IsPeriodic l h → ∀ p : ℕ,
    (ContDiff ℝ (⊤ : ℕ∞) h → ∀ j : ℕ,
      (∀ T : ℝ, ∃ C : ℝ, ∀ t ∈ Set.Icc 0 T,
        ∫⁻ ω, (⨆ x, ‖iteratedFDeriv ℝ j (flow η d v ξ 0 t h ω) x‖ₑ) ^ p ∂P ≤ ENNReal.ofReal C) ∧
      (1 ≤ p → Filter.Tendsto (fun t : ℝ => ∫⁻ ω,
          (⨆ x, ‖iteratedFDeriv ℝ j (fun y => flow η d v ξ 0 t h ω y - h y) x‖ₑ) ^ p ∂P)
        (𝓝[>] 0) (𝓝 0))) ∧
    (∀ T : ℝ, ∃ C : ℝ, ∀ t ∈ Set.Icc 0 T,
      ∫⁻ ω, (⨆ x, ‖flow η d v ξ 0 t h ω x‖ₑ) ^ p ∂P ≤ ENNReal.ofReal C) ∧
    (1 ≤ p → Filter.Tendsto (fun t : ℝ => ∫⁻ ω, (⨆ x, ‖flow η d v ξ 0 t h ω x - h x‖ₑ) ^ p ∂P)
      (𝓝[>] 0) (𝓝 0))

/-- **The tangent flow.** For `s ≤ t`, almost surely, for all periodic heights `h` at once, the map
`g ↦ H_t(g)` on `C(𝕋_l)` has the derivative `J = J_{s,t}(h)` at `h`, and
1. `‖J‖ ≤ 1`, and `‖J_{s,t}(h') - J_{s,t}(h)‖ ≤ 2 sup |h' - h|`;
2. `J a + c = exp(H_t(h') - H_t(h))` if `a + c > 0` and `h' = h + log(a + c)`.
For `s ≤ t ≤ r`, almost surely, `J_{s,r}(h) = J_{t,r}(H_t(h)) ∘ J_{s,t}(h)` for all periodic `h`. -/
def FlowTangent.Stmt : Prop :=
  ∀ (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞), 0 < d → 0 ≤ v → ENNReal.ofReal d ≤ l → l < ⊤ →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P → ∀ s t : ℝ, s ≤ t →
    (∀ᵐ ω ∂P, ∀ h : Height, IsPeriodic l h →
      HasFDerivAt
        (fun g : PeriodicHeight l => toPeriodic l (flow η d v ξ s t g.1.toContinuousMap ω))
        (flowTangent η d v ξ s t h ω) (toPeriodic l h) ∧
      ‖flowTangent η d v ξ s t h ω‖ ≤ 1 ∧
      (∀ h' : Height, IsPeriodic l h' →
        ‖flowTangent η d v ξ s t h' ω - flowTangent η d v ξ s t h ω‖ ≤
          2 * ‖toPeriodic l h' - toPeriodic l h‖) ∧
      ∀ (a : PeriodicHeight l) (c : ℝ) (h' : Height), (∀ x, 0 < a.1 x + c) →
        (∀ x, h' x = h x + Real.log (a.1 x + c)) →
        ∀ y, (flowTangent η d v ξ s t h ω a).1 y + c =
          Real.exp (flow η d v ξ s t h' ω y - flow η d v ξ s t h ω y)) ∧
    ∀ r : ℝ, t ≤ r → ∀ᵐ ω ∂P, ∀ h : Height, IsPeriodic l h →
      flowTangent η d v ξ s r h ω =
        (flowTangent η d v ξ t r (flow η d v ξ s t h ω) ω).comp (flowTangent η d v ξ s t h ω)

/-- **The derivative of a conditional expectation.** Let `Φ` be continuously differentiable on
`C(𝕋_l)` with `‖DΦ(g)‖ ≤ C(1 + ‖g‖)^N`, and `U_t(h) = E[Φ(flow 0 t h)]`, `n_t(h) = DU_t(h)`
(`fieldDeriv`). For `t ≥ 0`:
1. `U_t` is continuously differentiable on `C(𝕋_l)`, and for periodic `h`, with `H_t = flow 0 t h`,
   `Φ(H_t)` is integrable and `n_t(h)[a] = E[DΦ(H_t)[J_{0,t}(h) a]]`, an integrable expectation;
2. the Markov property: `n_{δ+t}(h)[a] = E[n_t(H_δ)[J_{0,δ}(h) a]]` for `δ ≥ 0`, an integrable
   expectation.
For every `T` there are `C'`, `N'` with `‖n_t(h)‖ ≤ C'(1 + ‖h‖)^{N'}` for `t ∈ [0, T]`; if `Φ` is
`K`-Lipschitz, then `‖n_t(h)‖ ≤ K` for every `t ≥ 0`. Continuity: `(t, h) ↦ n_t(h)[a]` is continuous
on `[0, ∞) × C(𝕋_l)` for every `a`, and `‖n_r(g) - n_r(h)‖ → 0` as `(r, g) → (t, h)`. -/
def SemigroupDerivative.Stmt : Prop :=
  ∀ (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞), 0 < d → 0 ≤ v → ENNReal.ofReal d ≤ l → l < ⊤ →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
  ∀ Φ : Height → ℝ, ContDiff ℝ 1 (onTorus l Φ) →
    (∃ (C : ℝ) (N : ℕ), ∀ g, ‖fderiv ℝ (onTorus l Φ) g‖ ≤ C * (1 + ‖g‖) ^ N) →
    let n := fun (t : ℝ) (h : Height) => fieldDeriv η d v P ξ t Φ h
    (∀ t : ℝ, 0 ≤ t →
      ContDiff ℝ 1 (onTorus l fun g => ∫ ω, Φ (flow η d v ξ 0 t g ω) ∂P) ∧
      ∀ h : Height, IsPeriodic l h →
        Integrable (fun ω => Φ (flow η d v ξ 0 t h ω)) P ∧
        ∀ a : PeriodicHeight l,
          let X := fun ω => fderiv ℝ (onTorus l Φ) (toPeriodic l (flow η d v ξ 0 t h ω))
            (flowTangent η d v ξ 0 t h ω a)
          let Y := fun (δ : ℝ) ω => n t (flow η d v ξ 0 δ h ω) (flowTangent η d v ξ 0 δ h ω a)
          Integrable X P ∧ n t h a = ∫ ω, X ω ∂P ∧
          ∀ δ : ℝ, 0 ≤ δ → Integrable (Y δ) P ∧ n (δ + t) h a = ∫ ω, Y δ ω ∂P) ∧
    (∀ T : ℝ, ∃ (C : ℝ) (N : ℕ), ∀ t ∈ Set.Icc 0 T, ∀ h : Height, IsPeriodic l h →
      ‖n t h‖ ≤ C * (1 + ‖toPeriodic l h‖) ^ N) ∧
    (∀ K, LipschitzWith K (onTorus l Φ) → ∀ t : ℝ, 0 ≤ t → ∀ h : Height, IsPeriodic l h →
      ‖n t h‖ ≤ K) ∧
    (∀ a : PeriodicHeight l, ContinuousOn
      (fun q : ℝ × PeriodicHeight l => n q.1 q.2.1.toContinuousMap a) (Set.Ici 0 ×ˢ Set.univ)) ∧
    ∀ t : ℝ, 0 ≤ t → ∀ g₀ : PeriodicHeight l, Filter.Tendsto
      (fun q : ℝ × PeriodicHeight l =>
        ‖n q.1 q.2.1.toContinuousMap - n q.1 g₀.1.toContinuousMap‖)
      (𝓝[Set.Ici 0] t ×ˢ 𝓝 g₀) (𝓝 0)

end KPZ.Foundations
