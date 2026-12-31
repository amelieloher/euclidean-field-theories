module

public import KPZ.Defs.Flow
public import KPZ.Defs.Growth
public import Mathlib.Probability.Moments.Variance

/-!
# The maximiser, the pairing `⟨m, w * m'⟩`, the value along the flow, conditional variances

Formalizes Section 2 ((2.3), the maximiser `m^x_s(H)`, `|n|²_w`), Section 2.1 (the lift of `m_s`
to `ℝ²`) and Lemma 5.2 (`m̄_t`, `𝒴_t`).

The smoothed height `F_s(H, x)` is `smoothedHeight` of `KPZ/Defs/Growth.lean`. Everything is
planar: for an `l`-periodic height the planar density `p_s(x-y) e^{h(y) - F_s(h,x)}` is the lift of
`m^x_s(h)` prescribed in Section 2.1, and the pairing with the periodised potential `w^l`
of two lifted measures is the pairing of the measures on `𝕋_l`.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ

variable (η : Mollifier) (d v : ℝ) {l : ℝ≥0∞} {Ω : Type*} [MeasurableSpace Ω]

/-- The maximiser `m^x_s(h)` of (2.3), lifted to the plane: the measure with density
`p_s(x - y) e^{h(y) - F_s(h,x)}`.

Section 2: "it is attained at `p_s(x-·) e^{H - F_s(H,x)}` ... The maximiser `m^x_s(H)`";
Section 2.1: "lift `m_s` to `ℝ²` by distributing the mass at `y ∈ 𝕋_l` among the points
`y + lℤ²` in proportion to the Gaussian weights `p_s` of `ℝ²`" — for periodic `h` the planar
density does exactly this. Used for `s > 0` and measurable `h` with `p_s(x-·) e^h` integrable, as
for continuous periodic `h`: then it is a probability measure, and it attains the maximum if
`h p_s(x-·) e^h` is integrable too. Elsewhere the measure defined here has no meaning (for
`h(y) = |y|²` and `s = 1` its mass is infinite). -/
def maximiser (s : ℝ) (h : Plane → ℝ) (x : Plane) : Measure Plane :=
  volume.withDensity fun y =>
    ENNReal.ofReal (heatKernel s (x - y) * Real.exp (h y - smoothedHeight s h x))

/-- The periodised pair potential `w^l = ∑_{β ∈ lℤ²} w(· - β)`.

Section 8.1, Section 8.2: "The spatial covariance satisfies `0 ≤ w^l ≤ w^l(0) = w(0)`". -/
def torusPotential (l : ℝ≥0∞) : Plane → ℝ := periodize l (pairPotential η d v)

/-- The pairing `⟨m, w^l * m'⟩ = ∬ w^l(y - z) m(dy) m'(dz)`; `pairing m m = |m|²_w`.

Section 2: "`|n|²_w = ∬ w(y - z) n(dy) n(dz)`" (on `𝕋_l`, hence `w^l` for lifted
measures). For finite measures the integrand is bounded by `w(0)` and continuous. -/
def pairing (l : ℝ≥0∞) (m m' : Measure Plane) : ℝ :=
  ∫ y, ∫ z, torusPotential η d v l (y - z) ∂m' ∂m

/-- The value along the flow, `𝒴_t = F_{S-t}(H_t, x) - F_S(H_0, x)` with `H_0 = h` and
`H_t = flow 0 t h`.

Lemma 5.2: "`𝒴_t = F_{S-t}(H_t,0) - F_S(H_0,0)`", at the
centre `x` (`x = 0` in the paper; several centres in Lemma 6.9, Lemma 7.1). Used for
`0 ≤ t < S`. -/
def valueAlong (ξ : NoiseSpace l → Ω → ℝ) (S t : ℝ) (h : Height) (x : Plane) (ω : Ω) : ℝ :=
  smoothedHeight (S - t) (flow η d v ξ 0 t h ω) x - smoothedHeight S h x

/-- `Var[Φ(H_t) | H_0 = h]`: the variance over the noise of `Φ(flow 0 t h)` at a fixed initial
height `h`.

See Section 2 ((2.5)) and Definition 2.1 ((2.8), (2.9)). Since `H_0` is independent of the
noise after `0`, the conditional variance given `H_0` of a measurable `Φ` with `Φ(H_t)` square
integrable is this function evaluated at `H_0` (background statement `CondVarianceLaw`). For an a.e.
strongly measurable variable on a probability space `variance` is `0` outside `L²`; on the domain of
`CondVarianceLaw` the variable is in `L²` for almost every initial height. -/
def condVariance (P : Measure Ω) (ξ : NoiseSpace l → Ω → ℝ) (t : ℝ) (Φ : Height → ℝ)
    (h : Height) : ℝ :=
  Var[fun ω => Φ (flow η d v ξ 0 t h ω); P]

end KPZ
