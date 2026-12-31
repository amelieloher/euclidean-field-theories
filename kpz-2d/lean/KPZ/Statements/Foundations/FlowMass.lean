module

public import KPZ.Defs.ValueAlong
public import KPZ.Defs.Products

/-!
# The flow as a mass of sampled paths: path representation, derivative

Source: Section 8.2 ((8.4), (8.5)) and the proof of Lemma 5.2 (the density `a_t` and
`Z_t = e^{𝒴_t}`).

Both statements are a.s. identities at fixed end point `y`, for ALL periodic initial heights at
once; they follow from (8.4) for the smooth version of the kernel (`KernelBound`, `FlowBasic`),
`BridgeSplit` and `ChapmanKolmogorov`. Neither needs independence of the initial height from
the noise.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.Foundations

/-- **The flow as a mass, with the position at the end of the active interval.** For `s < t`,
`b > 0` and `y`, almost surely, for every `l`-periodic height `h` and every measurable `f ≥ 0` on
the plane: `e^{F_b(H_t, y) - F_{t-s+b}(h, y)} ∫ f dm^y_b(H_t) =
∫ m^y_{t-s+b}(h)(dx) E^{x,y}_{s,t+b}[f(X_t) 𝒲_{[s,t]}(X)]`, with `H_t = flow s t h`.

Section 8.2, (8.4) composed with the heat kernel `p_b` (Chapman–Kolmogorov for the free bridge,
`BridgeSplit` at time `t`). With `f = 1`: the smoothed height of the flow is the logarithm of
the mass of the endpoint law `m^y_{t-s+b}(h) ⊗ δ_y` on `[s, t+b]` with active set `[s, t]`
(used for the stationary start, Sections 8.5 and 10.3, Step 5 of the proof of Lemma 8.5 and
Step 1 of the proof of Theorem 11.1). With `s = 0`, `t + b = S`, `y = 0`: `e^{𝒴_t} = M_{λ_h}(t)`
and `∫ f dm̄_t = M_{λ_h}(t)⁻¹ ∫ f(X_t) 𝒲_{[0,t]} dλ_h` for the law `λ_h` of the path that starts
from `m_S(h)` and runs as a bridge to `(S, 0)`: the representation behind `ValueDrift`
(proof of Lemma 5.2: "`a_t = p_{S-t} e^{H_t - F_S(H_0,0)}` and `Z_t = ∫ a_t = e^{𝒴_t}`").
Regular noise: the identity is claimed for all `h` and `f` at once. -/
def FlowMass.Stmt : Prop :=
  ∀ (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞), 0 < d → 0 ≤ v → ENNReal.ofReal d ≤ l → l < ⊤ →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
  ∀ (s t b : ℝ), s < t → 0 < b → ∀ y : Plane, ∀ᵐ ω ∂P, ∀ h : Height, IsPeriodic l h →
  ∀ f : Plane → ℝ≥0∞, Measurable f →
    ENNReal.ofReal (Real.exp (smoothedHeight b (flow η d v ξ s t h ω) y -
        smoothedHeight (t - s + b) h y)) *
      ∫⁻ z, f z ∂maximiser b (flow η d v ξ s t h ω) y =
    ∫⁻ x, ∫⁻ X, f (X t) * ENNReal.ofReal (weight η d v ξ (Set.Icc s t) X ω)
      ∂bridge s (t + b) x y ∂maximiser (t - s + b) h y

/-- **(8.5) for one interval.** For `s < t`, `b > 0` and `y`, almost surely,
for every periodic height `h`: the mass `M = ∫ Π^{[s,t]}_{s,t+b}(x, y) e^{h(x)} dx` is positive and
finite, `Q = M⁻¹ Π^{[s,t]}_{s,t+b}(·, y) e^{h} dx` is a probability law on the plane, and with
`F(g) = F_b(H_t(g), y)`:
1. for every periodic `φ`, the derivative at `ε = 0` of `F(h + εφ)` is `∫ φ dQ`;
2. for every periodic `u` with `|u| ≤ a`: `|F(h + u) - F(h) - ∫ u dQ| ≤ a²/2`.

So `F` has at `h` the differential `u ↦ ∫ u dQ` on continuous periodic heights with the
supremum norm, with operator norm at most one. That is the sense in which Proposition 11.18
and the formula (2.5) use the derivative (`fderiv` on the space `KPZ.PeriodicHeight` of
periodic heights). The directional clause 1 alone does not give the differential.

Section 8.2: "varying `H_s` by a continuous function `εφ` inserts `e^{εφ(x)}` in
(8.4). Differentiating under the integral in (2.3) thus weights the initial point by `φ(x)`."

This statement with `s := r` gives the derivative in the height at an intermediate time `r`, one
marginal at a time. The JOINT law of the positions at several cuts (Section 8.2 with `k ≥ 1`) is
a separate calculation, which is not stated here. -/
def FlowDerivative.Stmt : Prop :=
  ∀ (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞), 0 < d → 0 ≤ v → ENNReal.ofReal d ≤ l → l < ⊤ →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
  ∀ (s t b : ℝ), s < t → 0 < b → ∀ y : Plane, ∀ᵐ ω ∂P, ∀ h : Height, IsPeriodic l h →
    let density := fun x => transitionKernel η d v ξ (Set.Icc s t) s (t + b) x y ω *
      ENNReal.ofReal (Real.exp (h x))
    let M := ∫⁻ x, density x
    let Q := M⁻¹ • volume.withDensity density
    let F := fun g : Height => smoothedHeight b (flow η d v ξ s t g ω) y
    0 < M ∧ M < ⊤ ∧ IsProbabilityMeasure Q ∧
    (∀ φ : Height, IsPeriodic l φ →
      HasDerivAt (fun ε : ℝ => F (h + ε • φ)) (∫ x, φ x ∂Q) 0) ∧
    ∀ (u : Height) (a : ℝ), IsPeriodic l u → (∀ x, |u x| ≤ a) →
      |F (h + u) - F h - (∫ x, u x ∂Q)| ≤ a ^ 2 / 2

end KPZ.Foundations
