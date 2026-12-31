module

public import KPZ.Defs.Heights
public import KPZ.Defs.Products
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The flow of (2.2) on `𝕋_l`, defined by the Feynman–Kac formula (8.4)

Section 2 ((2.2)), Step 1 of the proof of Proposition 5.1, Section 8.2
(`W = √v η_d^l * ξ`, (8.3), (8.4)).

The flow is *defined* by (8.4) with the kernel `Π^{[s,t]}_{s,t}` of `KPZ/Defs/Products.lean`,
`e^{H_t(y)} = ∫_{ℝ²} Π^{[s,t]}_{s,t}(x,y) e^{H_s(x)} dx`.
That it is THE solution of (2.2) (existence, uniqueness, the integrated equation for almost
every noise) is the background statement `FlowSolves`, whose notion of solution is
`IsKPZSolution` below.

The flow is evaluated at a fixed noise process `ξ` and sample point `ω`, for every initial height
`h`. A white noise is only a jointly measurable process, so (8.4) is evaluated pointwise and
then made continuous by `toHeight` (agreement on a fixed countable dense set). Then
* `flow` is exactly measurable in `(h, ω)` (`FlowBasic`);
* for each `y`, almost surely, `flow … h ω y` is (8.4) at `y` for ALL periodic `h` at once
  (`FlowBasic`); almost surely `flow` is the logarithm of a smooth positive kernel against `e^h`
  for all `l`-periodic `h` and all `y` (`KernelBound`, `FlowBasic`).
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal Laplacian

namespace KPZ

variable (η : Mollifier) (d v : ℝ) {l : ℝ≥0∞} {Ω : Type*} [MeasurableSpace Ω]

/-- The right side of (8.4) before regularisation:
`y ↦ log ∫_{ℝ²} Π^{[s,t]}_{s,t}(x,y) e^{h(x)} dx` for `s < t`, and `h` itself for `t ≤ s`.

Section 8.2, (8.4): "`e^{H_t(y)} = ∫_{ℝ²} Π^{[s,t]}_{s,t}(x,y) e^{H_s(x)} dx`".
The integral is over the plane: for `l`-periodic `h` it equals the integral over `𝕋_l` of the
periodised kernel `∑_β Π(x + β, y)` (`torusKernel`). Zero duration is the identity
(Section 8.2); `t < s` does not occur. Where the integral is `0` or `∞` Lean's
`toReal` and `log` give `0`; for a white noise `ξ` and bounded `e^h`, in particular for periodic
`h`, this is a null set of `(y, ω)`. -/
def evolve (ξ : NoiseSpace l → Ω → ℝ) (s t : ℝ) (h : Plane → ℝ) (ω : Ω) (y : Plane) : ℝ :=
  if s < t then
    Real.log (∫⁻ x, transitionKernel η d v ξ (Set.Icc s t) s t x y ω *
      ENNReal.ofReal (Real.exp (h x))).toReal
  else h y

/-- The flow `H_t` of (2.2) at time `t` from the height `h` at time `s`, at the sample point
`ω`: the continuous function that agrees with (8.4) (`evolve`) on the fixed countable dense set
`denseSeq Plane`, and `0` if there is none (`toHeight`).

Section 8.2 ((8.4)), Proposition 5.1 ("From every continuous initial height,
(2.2) has a unique solution"). This is the solution of (2.2): background statement
`FlowSolves` (existence and uniqueness of a solution in the sense of `IsKPZSolution`, and its
agreement with `flow` at every time almost surely). Used for `s ≤ t`, finite `l`, `l`-periodic
continuous `h`; `flow … s s h ω = h` (`toHeight_of_continuous`). For other
heights (`l = ∞`, or not periodic) nothing is claimed: solutions on the plane are `pointHeight`,
`smoothedPointHeight` and the two-ended heights of `KPZ/Defs/Products.lean`. -/
def flow (ξ : NoiseSpace l → Ω → ℝ) (s t : ℝ) (h : Height) (ω : Ω) : Height :=
  toHeight (evolve η d v ξ s t h ω)

/-- The periodised kernel of the flow,
`Π^{[s,t],l}_{s,t}(x,y) = ∑_{β ∈ lℤ²} Π^{[s,t]}_{s,t}(x+β, y)`, at `z = (x, y)`, in `[0, ∞]`.

Section 8.1: "A superscript `l` periodises a planar kernel ... by summing over `lℤ²`".
For `l`-periodic `h`, `∫_{ℝ²} Π(x,y) e^{h(x)} dx = ∫_{cell} torusKernel(x,y) e^{h(x)} dx`. -/
def torusKernel (ξ : NoiseSpace l → Ω → ℝ) (s t : ℝ) (z : Plane × Plane) (ω : Ω) : ℝ≥0∞ :=
  ∑' β : lattice l, transitionKernel η d v ξ (Set.Icc s t) s t (z.1 + β) z.2 ω

/-- The increment `W_t(x) - W_s(x) = ξ(1_{[s,t]} √v η_d^l(x - ·))` of the noise primitive of
(2.2), as the noise integrated along the constant path at `x`.

Section 8.2: "We lift `W = √v η_d^l * ξ` of (2.2) periodically to the plane";
Step 1 of the proof of Proposition 5.1: "Write `W_t = √v η_d * B_t`". Only increments of `W`
are used. Covariance `E[noiseField s t x · noiseField s t y] = (t-s) w^l(x-y)`
(`PathProfile`), the covariance of (2.2). -/
def noiseField (ξ : NoiseSpace l → Ω → ℝ) (s t : ℝ) (x : Plane) (ω : Ω) : ℝ :=
  ξ (pathProfile η d v l (Set.Icc s t) (ContinuousMap.const ℝ x)) ω

/-- `H` is a solution of (2.2) on `[s, ∞)` with the noise `ξ` under `P` and initial height
`h` (random, measurable).

Section 2, (2.2): "`dH = ½(ΔH + |∇H|² - w(0)) dt + dW`,
`E[dW(x) dW(y)] = w(x-y) dt`"; Proposition 5.1: "From every continuous initial height,
(2.2) has a unique solution, smooth in space at positive times."

Reading of "solution": a process of periodic heights, continuous in time on `[s, ∞)` (uniformly in
space, by periodicity), twice differentiable in space at times `t > s` with derivatives of order
`≤ 2` jointly continuous in `(t, x)` on `(s, ∞) × ℝ²`, equal to `h` at time `s`, and satisfying
(2.2) integrated in time between any two times `s < r ≤ t`: for each such pair, almost surely,
for every `x`,
`H_t(x) = H_r(x) + ∫_r^t ½(ΔH_q + |∇H_q|² - w(0))(x) dq + (W_t - W_r)(x)`.
The equation is not required down to `r = s`: `h` is only continuous; continuity at `s` fixes the
solution. It is required for each pair `(r, t)` almost surely, not almost surely for all pairs:
the noise is a jointly measurable process, which may be altered on null sets along the non-smooth
family `t ↦ 1_{[r,t]}`. `w(0) = pairPotential η d v 0 = w^l(0)` (Section 8.2). -/
structure IsKPZSolution (ξ : NoiseSpace l → Ω → ℝ) (P : Measure Ω) (s : ℝ) (h : Ω → Height)
    (H : ℝ → Ω → Height) : Prop where
  /-- Each `H_t`, `t ≥ s`, is a random variable. -/
  measurable : ∀ t, s ≤ t → Measurable (H t)
  /-- Almost surely every `H_t`, `t ≥ s`, is `l`-periodic. -/
  periodic : ∀ᵐ ω ∂P, ∀ t, s ≤ t → IsPeriodic l (H t ω)
  /-- `H_s = h` almost surely. -/
  initial : ∀ᵐ ω ∂P, H s ω = h ω
  /-- Almost surely `t ↦ H_t` is continuous on `[s, ∞)`. -/
  continuousOn : ∀ᵐ ω ∂P, ContinuousOn (fun t => H t ω) (Set.Ici s)
  /-- Almost surely every `H_t`, `t > s`, is `C²` in space. -/
  contDiff : ∀ᵐ ω ∂P, ∀ t, s < t → ContDiff ℝ 2 (H t ω)
  /-- Almost surely the spatial derivatives of order `≤ 2` are jointly continuous on
  `(s, ∞) × ℝ²`. -/
  continuousOn_deriv : ∀ᵐ ω ∂P, ∀ j : ℕ, j ≤ 2 →
    ContinuousOn (fun p : ℝ × Plane => iteratedFDeriv ℝ j (H p.1 ω) p.2) (Set.Ioi s ×ˢ Set.univ)
  /-- (2.2) integrated on `[r, t]`, `s < r ≤ t`, almost surely for every `x`. -/
  equation : ∀ r t, s < r → r ≤ t → ∀ᵐ ω ∂P, ∀ x,
    H t ω x = H r ω x +
      (∫ q in r..t, (Δ (H q ω : Plane → ℝ) x + ‖fderiv ℝ (H q ω) x‖ ^ 2
        - pairPotential η d v 0) / 2) + noiseField η d v ξ r t x ω

end KPZ
