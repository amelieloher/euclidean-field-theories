module

public import Phi44.Defs.P1.LatticeOps
public import Phi44.Defs.P1b.Noise
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Topology.CompactOpen
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# The Langevin dynamics, the linear dynamics, the rescaled processes and the symbol `𝒜_R` (paper, lines 193–225)

All objects are generic in the probability space. Statements quantify over all solutions on all probability spaces; the
existence of solutions (which makes these statements non-vacuous) and their uniqueness are the background statements of
`Phi44.Statements.Foundations.P1b.Dynamics`.

* `IsLangevinSolution m g μ ξ φ P` (e.langevin, line 199, with mass `m` in place of `λ_c`): `φ` solves
  `∂_tφ = Δφ − mφ − gφ³ + √2ξ` in integral form, driven by the white noise `ξ` on `[0,∞) × ℤ⁴`, with initial law `μ`
  independent of `ξ` (of its values on `L²`, `noiseLpCoordinates`), in the class of Lemma 13.1 (`l.dynlimit`, line 4465): for
  every `t`, `∑ₓ e^{-|x|} sup_{t'≤t} φ(t',x)²` is finite. Uniqueness in this class is pathwise (line 4472), so no adaptedness is
  needed.
* `IsLinearSolution η ν ξ Φ P` (e.linear, line 204): weak solution `Φ(t) ∈ 𝓢'(ℝ⁴)` of `∂_tΦ = ηνΔΦ + √(2η)ξ`, driven by the
  white noise `ξ` on `[0,∞) × ℝ⁴`, with `Φ(0)` a Gaussian free field of covariance `[ν(−Δ)]^{-1}` independent of `ξ`, for
  `η, ν > 0`. The values are tempered distributions (continuous linear functionals on `𝓢(ℝ⁴)`), and the tested paths are
  continuous in `t` outside ONE null set for all test functions at once. With these two properties the weak
  form implies the mild form (Banach–Steinhaus gives equicontinuity on compact time intervals; test against the backward heat
  orbit), so the law of the tested paths is unique (`Phi44.LinearDynamicsUniqueLaw.Stmt`). The covariance is written in
  position space with the Green function `1/(4π²|x−y|²)` of `−Δ` on `ℝ⁴` (as in the paper's definition of `I`, line 155).
* `SchwartzTestFn = 𝓢(ℝ⁴, ℝ)` (named so as not to collide with the test functions `TestFn Q = C_c^∞(Q)` of Corollary 1.2).
* `rescaledTested φ R f t = ∫ f(y) Rφ(R²t, ⌊Ry⌋) dy`, the process `t ↦ Rφ(R²t, ⌊R·⌋)` tested against `f` (line 210; paper's
  `Φ_R(t)[f]`, line 4935).
* `PathSpace E = C([0,∞), E)` with the compact-open topology, which on continuous paths is local uniform convergence in `t`,
  and its Borel σ-algebra. "Converge jointly in law, locally uniformly in `t ∈ [0,∞)`" (line 209) is Mathlib's
  `TendstoInDistribution` of `PathSpace (Fin n → ℝ)`-valued random variables.
* `dynSymbol φ P R p = 𝒜_R(p)` by e.AR (line 219), `dynMobilityAt = η(R)` and `dynStiffnessAt = ν(R)` by e.nuR (line 223).
  The time derivative `∂_t𝔼[φ(0,0)φ(t,x)]` is the right derivative (`derivWithin` on `[0,∞)`; the values of a
  solution at negative times are unconstrained); it agrees with the two-sided derivative at every `t > 0`, the times of the
  integral in e.AR. These are literal formulas (`deriv`, `tsum`, `∫`, `⁻¹`, `limUnder`); `SymbolWellDefined φ P R` collects the
  conditions under which they are the paper's objects at `R`, and every statement that reads them asserts it.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology SchwartzMap Laplacian

namespace Phi44

variable {Ω : Type*} [MeasurableSpace Ω]

/-! ### The Langevin dynamics on `ℤ⁴` -/

/-- The drift `Δφ − mφ − gφ³` of e.langevin (line 199), with the mass `m` in place of `λ_c`. -/
def langevinDrift (m g : ℝ) (φ : Field) (x : Site) : ℝ :=
  latticeLaplacian φ x - m * φ x - g * φ x ^ 3

/-- The size `∑ₓ e^{-|x|} sup_{0≤t'≤t} φ(t',x)²` of a path up to time `t` (Lemma 13.1, line 4465), in `[0,∞]`. -/
def weightedPathSize (φ : ℝ → Field) (t : ℝ) : ℝ≥0∞ :=
  ∑' x, ENNReal.ofReal (Real.exp (-siteNorm x)) * ⨆ s ∈ Set.Icc 0 t, ENNReal.ofReal (φ s x ^ 2)

/-- `φ` is a solution of the Langevin equation `∂_tφ = Δφ − mφ − gφ³ + √2ξ` (e.langevin, line 199) with initial law `μ`
independent of the white noise `ξ` on `[0,∞) × ℤ⁴`, in the uniqueness class of Lemma 13.1 (line 4465).
The equation holds in integral form: `φ(t,x) = φ(0,x) + ∫₀ᵗ (Δφ − mφ − gφ³)(s,x) ds + √2 B_x(t)` with
`B_x(t) = ξ(1_{[0,t]×{x}})`, a.s. at each fixed time `t ≥ 0` and site `x`. The equation holds at all nonnegative times on one
full-measure event when `B_x` is taken in its continuous version (the one defined by the equation itself). -/
structure IsLangevinSolution (m g : ℝ) (μ : Measure Field) (ξ : (ℝ × Site → ℝ) → Ω → ℝ) (φ : ℝ → Ω → Field)
    (P : Measure Ω) : Prop where
  noise : IsWhiteNoise latticeNoiseIntensity ξ P
  initial_law : HasLaw (φ 0) μ P
  indep : IndepFun (φ 0) (noiseLpCoordinates latticeNoiseIntensity ξ) P
  continuous : ∀ᵐ ω ∂P, ∀ x, ContinuousOn (fun t => φ t ω x) (Set.Ici 0)
  growth : ∀ᵐ ω ∂P, ∀ t, weightedPathSize (fun s => φ s ω) t < ⊤
  integral_eq : ∀ t, 0 ≤ t → ∀ x, ∀ᵐ ω ∂P,
    φ t ω x = φ 0 ω x + (∫ s in (0 : ℝ)..t, langevinDrift m g (φ s ω) x) + √2 * ξ (timeSiteIndicator t x) ω

/-- Stationarity of a process on `[0,∞)`: its times are a.e.-measurable, and its finite-dimensional laws are invariant under
time shifts. -/
def IsStationaryProcess (φ : ℝ → Ω → Field) (P : Measure Ω) : Prop :=
  (∀ t, 0 ≤ t → AEMeasurable (φ t) P) ∧
    ∀ s, 0 ≤ s → ∀ (n : ℕ) (t : Fin n → ℝ), (∀ i, 0 ≤ t i) →
      P.map (fun ω i => φ (t i + s) ω) = P.map (fun ω i => φ (t i) ω)

/-- Reversibility of a process on `[0,∞)`: its times are a.e.-measurable, and on every interval `[0,T]` the time-reversed
process has the same finite-dimensional laws. -/
def IsReversibleProcess (φ : ℝ → Ω → Field) (P : Measure Ω) : Prop :=
  (∀ t, 0 ≤ t → AEMeasurable (φ t) P) ∧
    ∀ T, 0 ≤ T → ∀ (n : ℕ) (t : Fin n → ℝ), (∀ i, t i ∈ Set.Icc 0 T) →
      P.map (fun ω i => φ (T - t i) ω) = P.map (fun ω i => φ (t i) ω)

/-! ### The linear dynamics on `ℝ⁴` -/

/-- Real Schwartz test functions on `ℝ⁴`. -/
abbrev SchwartzTestFn := 𝓢(Space, ℝ)

/-- Real tempered distributions on `ℝ⁴`. -/
abbrev RealDistribution := SchwartzTestFn →L[ℝ] ℝ

/-- The covariance `⟨f, [ν(−Δ)]^{-1} h⟩ = ν^{-1} ∫∫ f(x) h(y) / (4π²|x−y|²) dx dy` of the Gaussian free field of covariance
`[ν(−Δ)]^{-1}` on `ℝ⁴` (line 206; `1/(4π²|x|²)` is the Green function of `−Δ` on `ℝ⁴`, line 155). A literal formula with two
Bochner integrals: their absolute convergence for all Schwartz `f`, `h` is the background
`Phi44.FreeFieldCovarianceIntegrable.Stmt`, asserted by every statement that reads `IsLinearSolution`. -/
def freeFieldCovariance (ν : ℝ) (f h : SchwartzTestFn) : ℝ :=
  ν⁻¹ * ∫ x : Space, ∫ y : Space, f x * h y / (4 * Real.pi ^ 2 * ‖x - y‖ ^ 2)

/-- `(s, y) ↦ 1_{[0,t]}(s) f(y)`, so that `ξ(1_{[0,t]} ⊗ f) = ∫₀ᵗ ξ(s)[f] ds`. -/
def timeTestFn (t : ℝ) (f : SchwartzTestFn) : ℝ × Space → ℝ :=
  fun z => (Set.Icc 0 t).indicator 1 z.1 * f z.2

/-- `Φ` is a (weak) solution of the linear dynamics `∂_tΦ = ηνΔΦ + √(2η)ξ` (e.linear, line 204) driven by the white noise
`ξ` on `[0,∞) × ℝ⁴`, with `Φ(0)` a Gaussian free field of covariance `[ν(−Δ)]^{-1}` independent of `ξ` (line 206), `η, ν > 0`:
outside one null set the tested paths `t ↦ Φ(t)[f]` are continuous on `[0,∞)` for every `f`, and for every test function `f` and
`t ≥ 0`, a.s., `Φ(t)[f] = Φ(0)[f] + ∫₀ᵗ Φ(s)[ηνΔf] ds + √(2η) ξ(1_{[0,t]} ⊗ f)`. -/
structure IsLinearSolution (η ν : ℝ) (ξ : (ℝ × Space → ℝ) → Ω → ℝ) (Φ : ℝ → Ω → RealDistribution)
    (P : Measure Ω) : Prop where
  mobility_pos : 0 < η
  stiffness_pos : 0 < ν
  noise : IsWhiteNoise continuumNoiseIntensity ξ P
  initial_gaussian : IsGaussianProcess (fun (f : SchwartzTestFn) ω => Φ 0 ω f) P
  initial_mean : ∀ f, ∫ ω, Φ 0 ω f ∂P = 0
  initial_covariance : ∀ f h, ∫ ω, Φ 0 ω f * Φ 0 ω h ∂P = freeFieldCovariance ν f h
  indep : IndepFun (fun ω (f : SchwartzTestFn) => Φ 0 ω f) (noiseLpCoordinates continuumNoiseIntensity ξ) P
  continuous : ∀ᵐ ω ∂P, ∀ f, ContinuousOn (fun t => Φ t ω f) (Set.Ici 0)
  integral_eq : ∀ f t, 0 ≤ t → ∀ᵐ ω ∂P,
    Φ t ω f = Φ 0 ω f + (∫ s in (0 : ℝ)..t, Φ s ω ((η * ν) • Δ f)) + √(2 * η) * ξ (timeTestFn t f) ω

/-! ### The rescaled processes and convergence in law -/

/-- `⌊Ry⌋ ∈ ℤ⁴`, componentwise. -/
def floorSite (R : ℝ) (y : Space) : Site :=
  fun k => ⌊R * y k⌋

/-- The process `t ↦ Rφ(R²t, ⌊R·⌋)` tested against `f` (line 210): `∫ f(y) Rφ(R²t, ⌊Ry⌋) dy` (the paper's `Φ_R(t)[f]`,
line 4935). A Bochner integral: Theorem D states its integrability. -/
def rescaledTested (φ : ℝ → Ω → Field) (R : ℝ) (f : SchwartzTestFn) (t : ℝ) (ω : Ω) : ℝ :=
  ∫ y : Space, f y * (R * φ (R ^ 2 * t) ω (floorSite R y))

/-- The continuous paths `C([0,∞), E)`, with the compact-open topology (local uniform convergence) and its Borel σ-algebra. -/
def PathSpace (E : Type*) [TopologicalSpace E] : Type _ := C(ℝ≥0, E)

instance {E : Type*} [TopologicalSpace E] : TopologicalSpace (PathSpace E) :=
  inferInstanceAs (TopologicalSpace C(ℝ≥0, E))

instance {E : Type*} [TopologicalSpace E] : MeasurableSpace (PathSpace E) := borel _

instance {E : Type*} [TopologicalSpace E] : BorelSpace (PathSpace E) := ⟨rfl⟩

/-- A path `[0,∞) → E` as an element of `PathSpace E`; the constant `0` if it is not continuous. Used only where the statement
asserts that the paths are a.s. continuous, so the default branch is a null event. -/
def toPath {E : Type*} [TopologicalSpace E] [Zero E] (X : ℝ≥0 → E) : PathSpace E :=
  open Classical in if h : Continuous X then ⟨X, h⟩ else ContinuousMap.const _ 0

/-- The joint path `t ↦ (Rφ(R²t, ⌊R·⌋)[f_j])_j` of the rescaled process tested against `f₁, …, fₙ`. -/
def rescaledPath (φ : ℝ → Ω → Field) (R : ℝ) {n : ℕ} (f : Fin n → SchwartzTestFn) (ω : Ω) : PathSpace (Fin n → ℝ) :=
  toPath fun t : ℝ≥0 => fun j => rescaledTested φ R (f j) t ω

/-- The joint path `t ↦ (Φ(t)[f_j])_j` of a distribution-valued process tested against `f₁, …, fₙ`. -/
def testedPath (Φ : ℝ → Ω → RealDistribution) {n : ℕ} (f : Fin n → SchwartzTestFn) (ω : Ω) : PathSpace (Fin n → ℝ) :=
  toPath fun t : ℝ≥0 => fun j => Φ t ω (f j)

/-! ### The symbol `𝒜_R`, the mobility and the stiffness at length `R` -/

/-- `𝔼[φ(0,0)φ(t,x)]` for a process `φ` (line 219). -/
def dynCorrelation (φ : ℝ → Ω → Field) (P : Measure Ω) (t : ℝ) (x : Site) : ℝ :=
  ∫ ω, φ 0 ω 0 * φ t ω x ∂P

/-- The integrand `e^{-t/R²} ∑ₓ e^{-ip·x} ∂_t𝔼[φ(0,0)φ(t,x)]` of e.AR (line 219), with the right derivative in `t`. -/
def dynLaplaceIntegrand (φ : ℝ → Ω → Field) (P : Measure Ω) (R : ℝ) (p : Fin 4 → ℝ) (t : ℝ) : ℂ :=
  (Real.exp (-t / R ^ 2) : ℂ) *
    ∑' x : Site, Complex.exp (-(Complex.I * (momentumDot p x : ℂ))) *
      (derivWithin (fun s => dynCorrelation φ P s x) (Set.Ici 0) t : ℂ)

/-- `1/𝒜_R(p) = −∫₀^∞ e^{-t/R²} ∑ₓ e^{-ip·x} ∂_t𝔼[φ(0,0)φ(t,x)] dt` (e.AR, line 219). The sum converges absolutely and the
integral exists by Lemma 13.3 (`l.kernel`); asserted by `SymbolWellDefined`. -/
def dynSymbolInv (φ : ℝ → Ω → Field) (P : Measure Ω) (R : ℝ) (p : Fin 4 → ℝ) : ℂ :=
  -∫ t in Set.Ioi (0 : ℝ), dynLaplaceIntegrand φ P R p t

/-- The symbol `𝒜_R(p)` of the dynamics (e.AR, line 219). Complex-valued as in the paper's formula; it is real by Lemma 13.8
(`l.analytic`). -/
def dynSymbol (φ : ℝ → Ω → Field) (P : Measure Ω) (R : ℝ) (p : Fin 4 → ℝ) : ℂ :=
  (dynSymbolInv φ P R p)⁻¹

/-- The mobility `η(R)` at length `R` (e.nuR, line 223): `p = 0` in `𝒜_R(p) = η(R)^{-1}R^{-2} + ν(R)|p|² + O_R(|p|⁴)` gives
`η(R) = (R²𝒜_R(0))^{-1}`. -/
def dynMobilityAt (φ : ℝ → Ω → Field) (P : Measure Ω) (R : ℝ) : ℂ :=
  ((R : ℂ) ^ 2 * dynSymbol φ P R 0)⁻¹

/-- The stiffness `ν(R)` at length `R` (e.nuR, line 223): the coefficient of `|p|²`, that is
`lim_{p→0, p≠0} (𝒜_R(p) − 𝒜_R(0))/|p|²`, which exists and is the coefficient whenever the expansion e.nuR holds
(`Phi44.CriticalSymbolExpansion.Stmt`). A `limUnder`: its convergence is part of `SymbolWellDefined`. -/
def dynStiffnessAt (φ : ℝ → Ω → Field) (P : Measure Ω) (R : ℝ) : ℂ :=
  limUnder (𝓝[≠] (0 : Fin 4 → ℝ)) fun p => (dynSymbol φ P R p - dynSymbol φ P R 0) / ((euclidNorm p : ℂ) ^ 2)

/-- Well-definedness of the symbol at length `R`: the conditions that make `dynSymbolInv`, `dynSymbol`, `dynMobilityAt` and
`dynStiffnessAt` the paper's objects (lines 216–224, Lemma 13.3 (i), Lemma 13.8): the correlations `𝔼[φ(0,0)φ(t,x)]` exist for
`t ≥ 0`, are differentiable in `t > 0` with absolutely summable derivatives, the integrand of e.AR is integrable on `(0,∞)` at
every real momentum, `1/𝒜_R(p)` is real and positive (so `𝒜_R(p)` is not the junk inverse of `0`), and the limit defining
`ν(R)` exists. -/
structure SymbolWellDefined (φ : ℝ → Ω → Field) (P : Measure Ω) (R : ℝ) : Prop where
  integrable_correlation : ∀ t : ℝ, 0 ≤ t → ∀ x : Site, Integrable (fun ω => φ 0 ω 0 * φ t ω x) P
  differentiableAt_correlation : ∀ t : ℝ, 0 < t → ∀ x : Site,
    DifferentiableAt ℝ (fun s => dynCorrelation φ P s x) t
  summable_deriv : ∀ t : ℝ, 0 < t → Summable fun x : Site => |deriv (fun s => dynCorrelation φ P s x) t|
  integrableOn_laplace : ∀ p : Fin 4 → ℝ, IntegrableOn (dynLaplaceIntegrand φ P R p) (Set.Ioi 0)
  inv_real_pos : ∀ p : Fin 4 → ℝ, (dynSymbolInv φ P R p).im = 0 ∧ 0 < (dynSymbolInv φ P R p).re
  tendsto_stiffnessAt : Tendsto (fun p => (dynSymbol φ P R p - dynSymbol φ P R 0) / ((euclidNorm p : ℂ) ^ 2))
    (𝓝[≠] (0 : Fin 4 → ℝ)) (𝓝 (dynStiffnessAt φ P R))

end Phi44
