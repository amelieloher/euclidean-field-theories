module

public import KPZ.Defs.Sec09a.Setting
public import KPZ.Statements.Transform
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-!
# The objects of Section 9.4: one interval of a partition

This file formalizes `𝔼_j`, `∂_j` and the energy `ℰ_t(s)`, the removal of noise at the ends, the
prior `ω_j`, `V_j` and the abrupt translation `𝒯_{j,x}` (all in Section 9.4), and the "functions of
the noise" of Lemma 9.22.

Everything is on the plane (`l = ∞`). Time intervals are `[a, b]`; in the statements
`a = js`, `b = (j+1)s` and `t = ns`.

## `𝔼_j` and `∂_j`: conditional expectations given the noise off `I_j`

Section 9.4: "Let `𝔼_j` denote integration over `ξ_{I_j}` with the rest of the noise
fixed. The effect of `I_j` on `X` and the energy of the partition are
`∂_j X = X - 𝔼_j[X]`, `ℰ_t(s) = ∑_{j<n} E[(∂_j 𝔉_t)²]`."

We take `𝔼_j X = E[X | 𝓗_j]`, Mathlib's `condExp` with respect to `𝓗_j = noiseSigma ξ (I_j × ℝ²)ᶜ`
(`offSlabSigma`), the σ-field of the noise off `I_j`. Since the noise on `I_j × ℝ²` is independent
of `𝓗_j` (`Foundations.NoiseIndependence`), integrating over `ξ_{I_j}` with the rest fixed is a
version of this conditional expectation. Reasons for this choice (rather than integration over an
independent copy of the noise on `I_j`):

* `∂_j` is then defined for every random variable, with no product structure on `Ω`.
  `integrateSlab` contracts `L^p` for `1 ≤ p`. Its complement `slabEffect` has norm at most
  two on `L^p` and is an orthogonal projection, hence a contraction, on `L²`. These are the bounds
  used in Lemmas 9.20, 9.21 and 9.22.
* The noise on each slab is independent of its off-slab σ-field. The latter is the join,
  modulo null sets, of the other slab fields and the exterior noise field. For a square
  integrable function of the slab noises, integrating over the slab is therefore the
  conditional projection used in Efron–Stein, `Var X ≤ ∑_j E[(X - E[X | 𝓗_j])²]`, after
  identifying `condExp` with `integrateOut` (`integrateOut_ae_eq_condExp`).
* The abrupt translation `𝒯_{j,x}` acts on the noise, not on `Ω`: `𝒯_{j,x} X` is `X` computed
  from the noise `abruptShift ξ a b x`. `abruptShift ξ a b x` has the same off-slab σ-field as
  `ξ`. On functions of the noise, translation commutes with the slab conditional projection by
  invariance of the Gaussian law on that slab. These identities are used modulo null sets. By
  Transform's `MapNoise`, `abruptShift ξ a b x` is again a white noise (a regular one if `ξ` is,
`Foundations.RegularStability`).

## The removal at the ends, the prior and `V_j`

Section 9.4: the noise on `[r-1, r+1]` is removed at each end `r ∈ (0,t)` of `I_j`
(`endsRemovedSet`); with all of `I_j` left free as well (`intervalFreeSet`) the positions at the
ends of `I_j` have the law `ω_j` (`intervalPrior`), and
`V_j = log ∫ e^{𝔉_{I_j} - γ̄ s} dω_j` (`intervalTilt`). The identities stated there are the
statement `IntervalDecomposition` of `Sec09b/Decomposition.lean`.

## Functions of the noise

Lemma 9.22 produces a random variable that is a function of the noise with a locality
property, and Lemma 9.23 translates it. A random variable is a function of the noise
when it is `g ∘ noiseConfig ξ` for `g` measurable on the configuration space `H → ℝ` with the
product σ-field (`noiseConfig ξ ω = (h ↦ ξ h ω)`); `noiseSigma ξ univ` is exactly the σ-field of
`noiseConfig ξ`, so every `σ(ξ)`-measurable real variable has this form (Doob–Dynkin). Its
translate is `g ∘ noiseConfig (abruptShift ξ a b x)`.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The σ-field `𝓗` of the noise off the time interval `[a, b]`, that is in `([a,b] × ℝ²)ᶜ`.

Section 9.4: "the σ-field `𝓗_j` of the noise off `I_j`". -/
@[instance_reducible]
def offSlabSigma (ξ : NoiseSpace ⊤ → Ω → ℝ) (a b : ℝ) : MeasurableSpace Ω :=
  noiseSigma ξ (timeSlab a b)ᶜ

/-- `𝔼_{[a,b]} X = E[X | 𝓗_{[a,b]}]`: integration over the noise of `[a, b]` with the rest of the
noise fixed.

Section 9.4: "Let `𝔼_j` denote integration over `ξ_{I_j}` with the rest of the noise
fixed." (Mathlib's `condExp`; `0` for a non-integrable `X`.) -/
def integrateSlab (P : Measure Ω) (ξ : NoiseSpace ⊤ → Ω → ℝ) (a b : ℝ) (X : Ω → ℝ) : Ω → ℝ :=
  P[X | offSlabSigma ξ a b]

/-- The effect `∂_{[a,b]} X = X - 𝔼_{[a,b]} X` of the noise of `[a, b]` on `X`.

Section 9.4: "`∂_j X = X - 𝔼_j[X]`". -/
def slabEffect (P : Measure Ω) (ξ : NoiseSpace ⊤ → Ω → ℝ) (a b : ℝ) (X : Ω → ℝ) : Ω → ℝ :=
  X - integrateSlab P ξ a b X

/-- The energy of the partition of `[0, ns]` into `I_j = [js, (j+1)s]`, `j < n`:
`ℰ(s) = ∑_{j<n} E[(∂_j X)²]`, for a random variable `X` (in the paper `X = 𝔉_t`, `t = ns`).

Section 9.4: "`ℰ_t(s) = ∑_{j<n} E[(∂_j 𝔉_t)²]`". The Bochner integral is a true integral
when `X` is square integrable (then so is `∂_j X`), which holds for `X = 𝔉_t` by
`Foundations.TwoEndedIntegrable`. -/
def partitionEnergy (P : Measure Ω) (ξ : NoiseSpace ⊤ → Ω → ℝ) (X : Ω → ℝ) (s : ℝ) (n : ℕ) :
    ℝ :=
  ∑ j ∈ Finset.range n, (∫ ω, slabEffect P ξ (j * s) ((j + 1) * s) X ω ^ 2 ∂P)

/-- The distance `𝔯(t) = √(t A(t))` on the plane, `A(t) = 1 + sd[𝔉_t]` for `t ≥ 2`.

Section 9.1: "`A(t) = 1 + sd[𝔉_t]` and `𝔯(t) = √(tA(t))`". -/
def growthRadius (η : Mollifier) (d v : ℝ) (P : Measure Ω) (ξ : NoiseSpace ⊤ → Ω → ℝ) (t : ℝ) :
    ℝ :=
  Real.sqrt (t * twoEndedGrowthSize η d v P ξ t)

/-- The active set of `𝔉_t` after removing the noise on `[r-1, r+1]` at each end `r ∈ (0, t)` of
`[a, b]`: `[1, t-1] \ ⋃_{r ∈ {a, b} ∩ (0, t)} [r-1, r+1]`.

Section 9.4: "To isolate `I_j` we remove the noise on `[r-1, r+1]` at each of its ends `r`
in `(0,t)`. This is the middle half of `[r-2, r+2] ⊆ [0, t]` since `s ≥ 4`." The interval
`[r-1, r+1]` is `middleHalf (r-2) (r+2)` of Lemma 8.5 (`Sec08/Removal.lean`). -/
def endsRemovedSet (t a b : ℝ) : Set ℝ :=
  Set.Icc 1 (t - 1) \ ⋃ r ∈ ({a, b} : Set ℝ) ∩ Set.Ioo 0 t, Set.Icc (r - 1) (r + 1)

/-- The active set with the ends removed and all of `[a, b]` left free.

Section 9.4: "We temporarily leave all of `I_j` free." -/
def intervalFreeSet (t a b : ℝ) : Set ℝ :=
  endsRemovedSet t a b \ Set.Icc a b

/-- The prior `ω_j`: given the noise, the law of the positions `(X_a, X_b)` of the path sampled
from the bridge `P^{0,0}_{0,t}` with active set `intervalFreeSet t a b`.

Section 9.4: "Given the noise, the two positions at its ends then have a law `ω_j`
determined by the σ-field `𝓗_j` of the noise off `I_j`." By Definition 8.1 the sampled path has
law `M⁻¹ 𝒲(X) P^{0,0}_{0,t}(dX)`. (Where the mass is `0` or `∞`, a null set, `M⁻¹` is Lean's `⊤`
or `0`.) -/
def intervalPrior (η : Mollifier) (d v : ℝ) (ξ : NoiseSpace ⊤ → Ω → ℝ) (t a b : ℝ) (ω : Ω) :
    Measure (Plane × Plane) :=
  ((mass η d v ξ (intervalFreeSet t a b) 0 t (Kernel.const Ω (Measure.dirac (0, 0))) ω)⁻¹ •
      (bridge 0 t 0 0).withDensity fun X =>
        ENNReal.ofReal (weight η d v ξ (intervalFreeSet t a b ∩ Set.Icc 0 t) X ω)).map
    fun X => (X a, X b)

/-- `V_j = log ∫ e^{𝔉_{a,b}(x,y) - γ(b-a)} ω_j(dx, dy)`, with the velocity `γ` as a parameter
(in the statements `γ = γ̄ = velocity`, `b - a = s`).

Section 9.4: "`V_j = log ∫ e^{𝔉_{I_j} - γ̄ s} dω_j`". We integrate the two-ended mass
`e^{𝔉_{a,b}(x,y)}` (`twoEndedMass`), which equals `exp ∘ twoEndedHeight` at every `(x, y)`
almost surely (`Foundations.TwoEndedConvex`), so that the identity `IntervalDecomposition` holds
with no version issue. Where the integral is `∞` (a null set) Lean's value is `log 0 = 0`. -/
def intervalTilt (η : Mollifier) (d v : ℝ) (ξ : NoiseSpace ⊤ → Ω → ℝ) (γ t a b : ℝ) (ω : Ω) :
    ℝ :=
  Real.log ((∫⁻ z, twoEndedMass η d v ξ a b z.1 z.2 ω ∂intervalPrior η d v ξ t a b ω).toReal) -
    γ * (b - a)

/-- The abrupt translation `𝒯_{j,x}` of the noise: on the times of `[a, b]` the noise is
translated by `x` in space, `ξ(r, y)` replaced by `ξ(r, y - x)`; off `[a, b]` it is unchanged.

Section 9.4: "For `x ∈ ℝ²`, let `𝒯_{j,x}` replace `ξ(r,y)` by `ξ(r,y-x)` on `I_j` alone.
This abrupt translation preserves the law of the noise." In the encoding of `Transform.lean`,
`(mapNoise S 1 ξ)(h) = ξ(h ∘ S)` with `S(r, y) = (r, y + x 1_{[a,b]}(r))`, and
`∫ h(r,y) ξ(r, y - x) dy = ∫ h(r, y + x) ξ(r, y) dy`. That it is a white noise is Transform's
`MapNoise` with `SpaceTimeMaps` (measurable `g = x 1_{[a,b]}`). -/
def abruptShift (ξ : NoiseSpace ⊤ → Ω → ℝ) (a b : ℝ) (x : Plane) : NoiseSpace ⊤ → Ω → ℝ :=
  mapNoise (l' := ⊤) (spaceTimeShift ⊤ 0 ((Set.Icc a b).indicator fun _ => x)) 1 ξ

/-- `h ∈ H` vanishes almost everywhere off the region `S` of space-time (the generators of
`noiseSigma ξ S`). -/
def SupportedIn {l : ℝ≥0∞} (h : NoiseSpace l) (S : Set (ℝ × Plane)) : Prop :=
  ∀ᵐ p ∂spaceTimeMeasure l, p ∉ S → h p = 0

/-- The configuration `h ↦ ξ h ω` of the noise at the sample point `ω`, a point of `H → ℝ` (with
the product σ-field). `noiseSigma ξ Set.univ` is the σ-field of this map. -/
def noiseConfig {l : ℝ≥0∞} (ξ : NoiseSpace l → Ω → ℝ) (ω : Ω) : NoiseSpace l → ℝ :=
  fun h => ξ h ω

/-- A function `c` of the noise configuration depends only on the noise off `[a, b]`: it takes the
same value at two configurations that agree on every `h` supported in `([a,b] × ℝ²)ᶜ`.

Lemma 9.22: "points of `ℝ²`, functions of the noise off `I_j`". -/
def DependsOnlyOffSlab {β : Type*} (a b : ℝ) (c : (NoiseSpace ⊤ → ℝ) → β) : Prop :=
  ∀ ζ ζ' : NoiseSpace ⊤ → ℝ,
    (∀ h : NoiseSpace ⊤, SupportedIn h (timeSlab a b)ᶜ → ζ h = ζ' h) → c ζ = c ζ'

/-- A function `g` of the noise configuration depends, given the noise off `[a, b]`, only on the
noise of `[a, b]` within distance `R` of the points `c(ζ)`: it takes the same value at two
configurations that agree on every `h` supported in `([a,b] × ℝ²)ᶜ` and on every `h` supported
in `[a, b] × ⋃_k B̄(c_k(ζ), R)`.

Lemma 9.22: "a random variable `G_j` that, given this noise, depends only on `ξ_{I_j}`
within distance `C(ε)𝔯(s)` of these points". -/
def DependsLocallyOnSlab {K : ℕ} (a b R : ℝ) (c : (NoiseSpace ⊤ → ℝ) → Fin K → Plane)
    (g : (NoiseSpace ⊤ → ℝ) → ℝ) : Prop :=
  ∀ ζ ζ' : NoiseSpace ⊤ → ℝ,
    (∀ h : NoiseSpace ⊤, (SupportedIn h (timeSlab a b)ᶜ ∨
        SupportedIn h (Set.Icc a b ×ˢ ⋃ k, Metric.closedBall (c ζ k) R)) → ζ h = ζ' h) →
      g ζ = g ζ'

end KPZ
