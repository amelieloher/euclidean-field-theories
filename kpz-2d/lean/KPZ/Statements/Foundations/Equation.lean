module

public import KPZ.Defs.Flow
public import Mathlib.Probability.Independence.Basic

/-!
# The flow solves (2.2): one step, the weak and mild forms, existence and uniqueness

Source: Section 2 ((2.2)), Proposition 5.1 ("From every
continuous initial height, (2.2) has a unique solution, smooth in space at positive times"),
Step 1 of the proof of Proposition 5.1, the mild form in Step 2 of the proof of Lemma 7.1,
Section 8.2 ((8.4) and its proof).

The flow is defined by (8.4); that it is the solution of (2.2) is `FlowSolves`, whose notion of
solution is `IsKPZSolution`. The main theorems speak of the flow; these statements justify the
reading. No statement of Sections 6-11 about `μ` needs them, except the mild form in Lemma 7.1
(Theorem B) and the spatial average of (2.2) where the paper uses it (the proof of Corollary 5.3,
Step 3 of the proof of Proposition 6.11, the proof of Proposition 7.6).

The initial height is random and independent of the noise after the initial time.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Laplacian

namespace KPZ.Foundations

/-- **One step of the flow from a smooth height** (the local expansion). For `0 < d ≤ l <
∞`, `v ≥ 0` there are `C`, `N` such that for every regular white noise, every `C³` periodic height
`h` with `osc h ≤ a` and `‖D^i h‖ ≤ b` (`1 ≤ i ≤ 3`), `0 < τ ≤ 1`, and every `x`, the remainder `D
= H_{s+τ}(x) - h(x) - (W_{s+τ} - W_s)(x)`, `H_{s+τ} = flow s (s+τ) h`, is square integrable, and
with `K = C e^{Na}(1+b)^N`: `|E[D] - ½τ(Δh + |∇h|² - w(0))(x)| ≤ K τ^{3/2}`, `E[D²] ≤ K τ²`.

Not a statement of the paper; it is the one place where the form of (2.2) comes out of
(8.4). `K` is exponential only in the oscillation and polynomial in the derivatives, because
along the flow `FlowSmoothing` gives exponential moments of the oscillation and of the logarithm
of the derivatives only. -/
def FlowOneStep.Stmt : Prop :=
  ∀ (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞), 0 < d → 0 ≤ v → ENNReal.ofReal d ≤ l → l < ⊤ →
  ∃ (C : ℝ) (N : ℕ),
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
  ∀ (a b : ℝ) (h : Height), IsPeriodic l h → ContDiff ℝ 3 h → osc h ≤ a →
    (∀ i : ℕ, 1 ≤ i → i ≤ 3 → ∀ x, ‖iteratedFDeriv ℝ i h x‖ ≤ b) →
  ∀ s τ : ℝ, 0 < τ → τ ≤ 1 → ∀ x : Plane,
    let D := fun ω => flow η d v ξ s (s + τ) h ω x - h x - noiseField η d v ξ s (s + τ) x ω
    let K := C * Real.exp (N * a) * (1 + b) ^ N
    MemLp D 2 P ∧
    |(∫ ω, D ω ∂P) - τ / 2 * (Δ (h : Plane → ℝ) x + ‖fderiv ℝ h x‖ ^ 2 - pairPotential η d v 0)| ≤
      K * τ ^ (3 / 2 : ℝ) ∧
    ∫ ω, D ω ^ 2 ∂P ≤ K * τ ^ 2

/-- **The flow solves (2.2) against test functions.** For `s < r ≤ t`, a random
height `h`, almost surely periodic and independent of the noise after `s`, and a `C³` test `φ(q,
x)` periodic in `x`, almost surely `∫_{𝕋_l} φ_t H_t - ∫_{𝕋_l} φ_r H_r = ξ(g) + ∫_r^t ∫_{𝕋_l} [(∂_q
φ + ½Δφ) H_q + ½ φ (|∇H_q|² - w(0))] dx dq`, `H_q = flow s q h`, where `g(q, z) = 1_{[r,t]}(q) √v
∫_{𝕋_l} φ(q, x) η^l_d(x - z) dx`, so that `ξ(g) = ∫_r^t ∫ φ_q dW_q`.

(2.2) (Section 2) tested against `φ`. Not a statement of the paper: it is how the
equation is verified for the flow. -/
def FlowWeak.Stmt : Prop :=
  ∀ (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞), 0 < d → 0 ≤ v → ENNReal.ofReal d ≤ l → l < ⊤ →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
  ∀ (s r t : ℝ), s < r → r ≤ t →
  ∀ h : Ω → Height, Measurable h → (∀ᵐ ω ∂P, IsPeriodic l (h ω)) →
    Indep (MeasurableSpace.comap h inferInstance) (noiseSigma ξ (Set.Ici s ×ˢ Set.univ)) P →
  ∀ φ : ℝ × Plane → ℝ, ContDiff ℝ 3 φ → (∀ q, IsPeriodic l fun x => φ (q, x)) →
  ∃ g : NoiseSpace l,
    g =ᵐ[spaceTimeMeasure l] (fun p => (Set.Icc r t).indicator 1 p.1 * Real.sqrt v *
      ∫ x in cell l, φ (p.1, x) * periodize l (rescale d η) (x - p.2)) ∧
    ∀ᵐ ω ∂P, (∫ x in cell l, φ (t, x) * flow η d v ξ s t (h ω) ω x) =
      (∫ x in cell l, φ (r, x) * flow η d v ξ s r (h ω) ω x) + ξ g ω +
      ∫ q in r..t, ∫ x in cell l,
        (fderiv ℝ φ (q, x) (1, 0) + (Δ fun y => φ (q, y)) x / 2) * flow η d v ξ s q (h ω) ω x +
        φ (q, x) * (‖fderiv ℝ (flow η d v ξ s q (h ω) ω) x‖ ^ 2 - pairPotential η d v 0) / 2

/-- **The mild form.** For `s < r < t` and a random height `h`, almost surely periodic and
independent of the noise after `s`, almost surely, for every `x`:
`H_t(x) = (p_{t-r} * H_r)(x) + ½ ∫_r^t (p_{t-q} * (|∇H_q|² - w(0)))(x) dq + ξ(g_x)`,
`g_x(q, z) = 1_{[r,t]}(q) √v (p_{t-q} * η^l_d)(x - z)` (planar convolutions of periodic functions,
that is, the heat semigroup of `𝕋_l`), so that `ξ(g_x) = ∫_r^t (P_{t-q} dW_q)(x)`.

Step 2 of the proof of Lemma 7.1: "The noise cancels in the equation for `φ -
√v H^lin`. In its mild form the initial term tends to zero as the initial time tends to `-∞`" —
the mild form of (2.2) with the same noise. The limit of the start to `-∞` and `H^lin` belong
to Lemma 7.1 (Theorem B). -/
def FlowMild.Stmt : Prop :=
  ∀ (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞), 0 < d → 0 ≤ v → ENNReal.ofReal d ≤ l → l < ⊤ →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
  ∀ (s r t : ℝ), s < r → r < t →
  ∀ h : Ω → Height, Measurable h → (∀ᵐ ω ∂P, IsPeriodic l (h ω)) →
    Indep (MeasurableSpace.comap h inferInstance) (noiseSigma ξ (Set.Ici s ×ˢ Set.univ)) P →
  ∃ g : Plane → NoiseSpace l,
    (∀ x, g x =ᵐ[spaceTimeMeasure l] (fun p => (Set.Icc r t).indicator 1 p.1 * Real.sqrt v *
      ∫ y, heatKernel (t - p.1) (x - y) * periodize l (rescale d η) (y - p.2))) ∧
    ∀ᵐ ω ∂P, ∀ x : Plane, flow η d v ξ s t (h ω) ω x =
      (∫ y, heatKernel (t - r) (x - y) * flow η d v ξ s r (h ω) ω y) +
      (∫ q in r..t, ∫ y, heatKernel (t - q) (x - y) *
        (‖fderiv ℝ (flow η d v ξ s q (h ω) ω) y‖ ^ 2 - pairPotential η d v 0)) / 2 + ξ (g x) ω

/-- **Existence.** Let `h` be a random height at time `s`, almost surely periodic,
independent of the noise after `s`. Then there is a solution `H` of (2.2) from `h` in the
sense of `IsKPZSolution`; at every time `t ≥ s` it agrees almost surely with `flow s t h`;
and almost surely `H_t` is `C^∞` in space at all times `t > s`
(the drift is integrable in time in every `C^j`).

Proposition 5.1: "From every continuous initial height, (2.2) has a unique solution,
smooth in space at positive times"; Section 8.2: "For continuous `H_s` on the torus
independent of the noise after `s`, the Feynman–Kac formula gives, almost surely, (8.4)".
This is the link between the flow of the main theorems and the equation. -/
def FlowSolves.partExistence.Stmt : Prop :=
  ∀ (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞), 0 < d → 0 ≤ v → ENNReal.ofReal d ≤ l → l < ⊤ →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
  ∀ (s : ℝ) (h : Ω → Height), Measurable h → (∀ᵐ ω ∂P, IsPeriodic l (h ω)) →
    Indep (MeasurableSpace.comap h inferInstance) (noiseSigma ξ (Set.Ici s ×ˢ Set.univ)) P →
    ∃ H, IsKPZSolution η d v ξ P s h H ∧
      (∀ t, s ≤ t → ∀ᵐ ω ∂P, H t ω = flow η d v ξ s t (h ω) ω) ∧
      ∀ᵐ ω ∂P, ∀ t, s < t → ContDiff ℝ (⊤ : ℕ∞) (H t ω)

/-- **Uniqueness.** Two solutions of (2.2) from the same random height with the same
noise agree almost surely at all times `t ≥ s` simultaneously.

Proposition 5.1. No independence of `h` and the noise is assumed, and `ξ` may be any
function: the noise enters only through the same term in both equations. -/
def FlowSolves.partUniqueness.Stmt : Prop :=
  ∀ (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞), 0 < d → 0 ≤ v → ENNReal.ofReal d ≤ l → l < ⊤ →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace l → Ω → ℝ) (s : ℝ) (h : Ω → Height) (H H' : ℝ → Ω → Height),
    IsKPZSolution η d v ξ P s h H → IsKPZSolution η d v ξ P s h H' →
      ∀ᵐ ω ∂P, ∀ t, s ≤ t → H t ω = H' t ω

/-- **The flow is the unique solution of (2.2)** (`FlowSolves`): existence and uniqueness
together. -/
def FlowSolves.Stmt : Prop := FlowSolves.partExistence.Stmt ∧ FlowSolves.partUniqueness.Stmt

end KPZ.Foundations
