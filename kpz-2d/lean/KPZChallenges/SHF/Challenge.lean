module

public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Theorems A and B of the stochastic heat flow paper, stated from Mathlib alone

Armstrong and Loher, *Weak and strong coupling for the critical two-dimensional stochastic heat
flow*: Theorem A (a stationary measure, with its
regularity) and Theorem B (weak and strong coupling). Theorems C–F of the paper are the
challenges `SHFFluct` and `SHFPolymer`.

The file defines the plane and the torus, white noise, the Feynman–Kac solution of the KPZ
equation with a smooth cutoff and its stationary solutions on a torus (as in the companion papers),
the critical window `R_* = ε e^{2π/v}` (Section 1.1), random flows of measures on `ℝ² × ℝ²` and
their convergence in law, the limit points of the kernels of the equation (the flow `Z^θ`, see
below), the joins `ν •_ς ζ` and the measurements of Definition 1.1. The statements are
`TheoremA.Stmt`, `Stationary.partRegularity.Stmt` and `TheoremB.Stmt`; the three theorems at the
end of the file assert them. The definitions are copies of those of the library `KPZ`, which
proves the theorems: see `Solution.lean`. References such as Section 4 and (1.6) are to sections
and equations of the paper; (KPZ) is the equation `dH = ½(ΔH + |∇H|² - v ρ_ε(0)) dt + dW` for
`H = log Z`, `Z` the solution of (1.2).

*The flow.* The paper names the flow SHF(θ) of Tsai and uses its uniqueness. Here the flow is
any limit point: a random flow `Z` that is the limit in law of the kernels `𝒵_{s,t}(x,y) dx dy`
of the mollified equation, in units of `R_*`, along some strengths `v_k → 0` (`IsRefLimitPoint`),
read in the unit `R_*(θ)` (`IsLimitPoint`). Every statement holds for every limit point, with the
same constants. Convergence in law of random measures is convergence of the finite-dimensional
laws of their pairings with compactly supported continuous test functions.
-/

@[expose] public noncomputable section

namespace KPZChallenges.SHF

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal Convolution InnerProductSpace Laplacian CompactlySupported

/-! ### The plane and the torus -/
/-- The plane `ℝ²`, with its Euclidean norm. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- A continuous path in the plane, indexed by all real times. -/
abbrev Path := C(ℝ, Plane)

/-- The lattice of periods `lℤ²` of the torus `𝕋_l`, and `{0}` for `l = ∞`. -/
def lattice (l : ℝ≥0∞) : Set Plane :=
  Set.range fun m : Fin 2 → ℤ => l.toReal • WithLp.toLp 2 (fun i => (m i : ℝ))

/-- The periodisation `f^l(x) = ∑_{β ∈ lℤ²} f(x - β)` of a planar kernel; `f^∞ = f`. -/
def periodize (l : ℝ≥0∞) (f : Plane → ℝ) (x : Plane) : ℝ := ∑' β : lattice l, f (x - β)

/-- The open fundamental cell `(-l/2, l/2)²` of `𝕋_l`, and the whole plane for `l = ∞`. -/
def cell (l : ℝ≥0∞) : Set Plane := {x | ∀ i, ENNReal.ofReal (2 * |x i|) < l}

/-- The heat kernel of `½Δ` on the plane, `p_t(x) = (2πt)⁻¹ exp(-|x|²/(2t))`. -/
def heatKernel (t : ℝ) (x : Plane) : ℝ := (2 * Real.pi * t)⁻¹ * Real.exp (-‖x‖ ^ 2 / (2 * t))

/-- The rescaled kernel `f_d(x) = d⁻² f(x/d)`. -/
def rescale (d : ℝ) (f : Plane → ℝ) (x : Plane) : ℝ := (d ^ 2)⁻¹ * f (d⁻¹ • x)

/-! ### Brownian bridges -/
section
open scoped unitInterval
/-- The Schauder function `S_m` for `m ≥ 1`. Write `m = 2ⁿ + k` with `0 ≤ k < 2ⁿ`; then
`S_m(t) = 2^{-n/2} Λ(2ⁿt - k)` with the tent `Λ(u) = max(0, min(u, 1 - u))`, of height `1/2`. -/
def schauder (m : ℕ) (t : ℝ) : ℝ :=
  (2 : ℝ) ^ (-(Nat.log 2 m : ℝ) / 2) *
    max 0 (min (2 ^ Nat.log 2 m * t - (m - 2 ^ Nat.log 2 m : ℕ))
      (1 - (2 ^ Nat.log 2 m * t - (m - 2 ^ Nat.log 2 m : ℕ))))

/-- The continuous path `t ↦ S_m(t) v` on `[0,1]`, for `v ∈ ℝ²`. -/
def schauderPath (m : ℕ) (v : Plane) : C(I, Plane) :=
  ⟨fun t => schauder m t • v, by unfold schauder; fun_prop⟩

/-- The Lévy–Ciesielski series `b = ∑_{m ≥ 0} S_{m+1} g_m` in `C([0,1], ℝ²)` (sup norm). -/
def levyCiesielski (g : ℕ → Plane) : C(I, Plane) := ∑' m : ℕ, schauderPath (m + 1) (g m)

/-- The law of the standard planar Brownian bridge of generator `½Δ`, from `0 ∈ ℝ²` at time `0` to
`0` at time `1`: the image of the law of an i.i.d. sequence of standard Gaussian vectors of `ℝ²` under the
Lévy–Ciesielski series. -/
def stdBridge : Measure C(I, Plane) :=
  (Measure.infinitePi fun _ : ℕ => stdGaussian Plane).map levyCiesielski

/-- The affine map from a standard bridge `b` to the bridge from `(s,x)` to `(t,y)`:
`X_r = x + θ (y - x) + √(t-s) b(θ)` with `θ = (r-s)/(t-s)` clipped to `[0,1]`. -/
def bridgePath (s t : ℝ) (x y : Plane) (b : C(I, Plane)) : Path :=
  ⟨fun r => x + (Set.projIcc 0 1 zero_le_one ((r - s) / (t - s)) : ℝ) • (y - x) +
      Real.sqrt (t - s) • b (Set.projIcc 0 1 zero_le_one ((r - s) / (t - s))), by fun_prop⟩

/-- The law `P^{x,y}_{s,t}` of the Brownian bridge of generator `½Δ` from `(s,x)` to `(t,y)`. -/
def bridge (s t : ℝ) (x y : Plane) : Measure Path := stdBridge.map (bridgePath s t x y)
end

/-! ### The mollifier -/
section
open scoped ContDiff
/-- A mollifier: a smooth, radial, nonnegative function on `ℝ²` with integral one, supported in
the closed disk `B_{1/8}`. -/
structure Mollifier where
  /-- The function `η`. -/
  toFun : Plane → ℝ
  /-- `η` is smooth (`C^∞`). -/
  contDiff : ContDiff ℝ ∞ toFun
  /-- `η` is radial. -/
  radial : ∀ x y : Plane, ‖x‖ = ‖y‖ → toFun x = toFun y
  /-- `η ≥ 0`. -/
  nonneg : ∀ x, 0 ≤ toFun x
  /-- `∫ η = 1`. -/
  integral_eq_one : ∫ x, toFun x = 1
  /-- `η` vanishes outside `B_{1/8}`. -/
  support_subset : Function.support toFun ⊆ Metric.closedBall 0 (1 / 8)

namespace Mollifier
instance : CoeFun Mollifier fun _ => Plane → ℝ := ⟨Mollifier.toFun⟩

/-- The autocorrelation `ρ = η * η̌` of the mollifier, `ρ(x) = ∫ η(t) η(t - x) dt`. -/
def autocorr (η : Mollifier) : Plane → ℝ := (η : Plane → ℝ) ⋆ fun x => η (-x)

end Mollifier
/-- The pair potential `w = v ρ_d` on the plane (not periodised). -/
def pairPotential (η : Mollifier) (d v : ℝ) (x : Plane) : ℝ := v * rescale d η.autocorr x
end

/-! ### Heights -/
/-- A height: a continuous function on the plane, with the compact-open topology (locally uniform
convergence) and its Borel σ-algebra. -/
abbrev Height := C(Plane, ℝ)

/-- `h` is `l`-periodic: `h(x + a) = h(x)` for every period `a ∈ lℤ²`. Every function is
`∞`-periodic (the lattice of `l = ∞` is `{0}`). -/
def IsPeriodic (l : ℝ≥0∞) (h : Plane → ℝ) : Prop := ∀ a ∈ lattice l, ∀ x, h (x + a) = h x

/-- The spatial average `⟨h⟩ = l⁻² ∫_{𝕋_l} h` over the torus, computed on the fundamental cell. -/
def cellMean (l : ℝ≥0∞) (h : Plane → ℝ) : ℝ := (l.toReal ^ 2)⁻¹ * ∫ x in cell l, h x

/-- The representative of mean zero, `h - ⟨h⟩`. -/
def center (l : ℝ≥0∞) (h : Height) : Height := h - ContinuousMap.const Plane (cellMean l h)

/-- The continuous function that agrees with `f` at the points `denseSeq Plane n` of a fixed
countable dense set, and `0` if there is none. -/
def toHeight (f : Plane → ℝ) : Height :=
  open Classical in
  if hf : ∃ g : Height, ∀ n, g (TopologicalSpace.denseSeq Plane n) =
    f (TopologicalSpace.denseSeq Plane n) then hf.choose else 0

/-! ### White noise -/
/-- Lebesgue measure `dr ⊗ dx` on `ℝ × cell l`: the measure of space-time `ℝ × 𝕋_l`, with
`𝕋_l` represented by its fundamental cell (`ℝ × ℝ²` for `l = ∞`). -/
def spaceTimeMeasure (l : ℝ≥0∞) : Measure (ℝ × Plane) :=
  (volume : Measure (ℝ × Plane)).restrict (Set.univ ×ˢ cell l)

/-- The Hilbert space `H = L²(ℝ × 𝕋_l)` indexing white noise on `ℝ × 𝕋_l`. -/
abbrev NoiseSpace (l : ℝ≥0∞) := Lp ℝ 2 (spaceTimeMeasure l)

/-- The Borel σ-algebra of `H`. -/
instance (l : ℝ≥0∞) : MeasurableSpace (NoiseSpace l) := borel _

/-- White noise on `ℝ × 𝕋_l`: a centred Gaussian process indexed by `H = L²(ℝ × 𝕋_l)` whose
covariance is the inner product of `H`, and which is jointly measurable in `(h, ω)`. -/
structure IsWhiteNoise (l : ℝ≥0∞) {Ω : Type*} [MeasurableSpace Ω]
    (ξ : NoiseSpace l → Ω → ℝ) (P : Measure Ω) : Prop where
  /-- `(h, ω) ↦ ξ h ω` is measurable for the product of the Borel σ-algebra of `H` and the
  σ-algebra of `Ω`. -/
  measurable_uncurry : Measurable (Function.uncurry ξ)
  /-- Every finite family `(ξ h₁, …, ξ hₙ)` is a Gaussian vector. -/
  isGaussianProcess : IsGaussianProcess ξ P
  /-- `E[ξ h] = 0`. -/
  integral_eq_zero : ∀ h, ∫ ω, ξ h ω ∂P = 0
  /-- `E[ξ h ξ h'] = ⟨h, h'⟩_H`. -/
  integral_mul : ∀ h h', ∫ ω, ξ h ω * ξ h' ω ∂P = ⟪h, h'⟫_ℝ

/-- The σ-algebra of the noise in a region `S` of space-time: generated by the variables `ξ h`
with `h` vanishing almost everywhere off `S`. -/
@[instance_reducible]
def noiseSigma {l : ℝ≥0∞} {Ω : Type*} (ξ : NoiseSpace l → Ω → ℝ) (S : Set (ℝ × Plane)) :
    MeasurableSpace Ω :=
  ⨆ (h : NoiseSpace l) (_ : ∀ᵐ p ∂spaceTimeMeasure l, p ∉ S → h p = 0),
    MeasurableSpace.comap (ξ h) inferInstance

/-- The function `f_X(r, z) = √v 1_I(r) η_d^l(X_r - z)` on `ℝ × ℝ²`. -/
def pathProfileFun (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞) (I : Set ℝ) (X : Path) :
    ℝ × Plane → ℝ :=
  fun p => Real.sqrt v * I.indicator 1 p.1 * periodize l (rescale d η) (X p.1 - p.2)

/-- The element `f_X` of `H = L²(ℝ × 𝕋_l)`, so that `∫_I W(dr, X_r) = ξ(f_X)`. -/
def pathProfile (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞) (I : Set ℝ) (X : Path) : NoiseSpace l :=
  open Classical in
  if h : MemLp (pathProfileFun η d v l I X) 2 (spaceTimeMeasure l) then h.toLp _ else 0

/-- A white noise whose values along smooth finite-dimensional families of test functions are
almost surely continuous in the parameter. -/
structure IsRegularWhiteNoise (l : ℝ≥0∞) {Ω : Type*} [MeasurableSpace Ω]
    (ξ : NoiseSpace l → Ω → ℝ) (P : Measure Ω) : Prop extends IsWhiteNoise l ξ P where
  /-- Along every smooth finite-dimensional family of test functions, the noise is almost surely
  continuous in the parameter. -/
  continuous_smooth : ∀ (n : ℕ) (g : (Fin n → ℝ) → NoiseSpace l), ContDiff ℝ (⊤ : ℕ∞) g →
    ∀ᵐ ω ∂P, Continuous fun a => ξ (g a) ω

/-! ### The path weight and the two-ended height -/
section
variable (η : Mollifier) (d v : ℝ) {l : ℝ≥0∞} {Ω : Type*} [MeasurableSpace Ω]
/-- The weight `𝒲_I(X) = exp(∫_I W(dr, X_r) - ½ w(0) |I|)` of a path, with
`∫_I W(dr, X_r) = ξ(f_X)`. -/
def weight (ξ : NoiseSpace l → Ω → ℝ) (I : Set ℝ) (X : Path) (ω : Ω) : ℝ :=
  Real.exp (ξ (pathProfile η d v l I X) ω - pairPotential η d v 0 * (volume I).toReal / 2)

/-- The kernel `Π^I_{s,t}(x,y) = p_{t-s}(y-x) E^{x,y}_{s,t}[𝒲_{I ∩ [s,t]}(X)]`, in `[0, ∞]`. -/
def transitionKernel (ξ : NoiseSpace l → Ω → ℝ) (I : Set ℝ) (s t : ℝ) (x y : Plane) (ω : Ω) :
    ℝ≥0∞ :=
  ENNReal.ofReal (heatKernel (t - s) (y - x)) *
    ∫⁻ X, ENNReal.ofReal (weight η d v ξ (I ∩ Set.Icc s t) X ω) ∂bridge s t x y
end

/-! ### The equation and its solution -/
section
variable (η : Mollifier) (d v : ℝ) {l : ℝ≥0∞} {Ω : Type*} [MeasurableSpace Ω]
/-- The right side of the Feynman–Kac formula before regularisation:
`y ↦ log ∫_{ℝ²} Π^{[s,t]}_{s,t}(x,y) e^{h(x)} dx` for `s < t`, and `h` itself for `t ≤ s`. -/
def evolve (ξ : NoiseSpace l → Ω → ℝ) (s t : ℝ) (h : Plane → ℝ) (ω : Ω) (y : Plane) : ℝ :=
  if s < t then
    Real.log (∫⁻ x, transitionKernel η d v ξ (Set.Icc s t) s t x y ω *
      ENNReal.ofReal (Real.exp (h x))).toReal
  else h y

/-- The flow `H_t` of (KPZ) at time `t` from the height `h` at time `s`, at the sample point
`ω`: the continuous function that agrees with the Feynman–Kac formula (`evolve`) on the fixed countable dense set
`denseSeq Plane`, and `0` if there is none (`toHeight`). -/
def flow (ξ : NoiseSpace l → Ω → ℝ) (s t : ℝ) (h : Height) (ω : Ω) : Height :=
  toHeight (evolve η d v ξ s t h ω)

/-- The increment `W_t(x) - W_s(x) = ξ(1_{[s,t]} √v η_d^l(x - ·))` of the noise primitive of
(KPZ), as the noise integrated along the constant path at `x`. -/
def noiseField (ξ : NoiseSpace l → Ω → ℝ) (s t : ℝ) (x : Plane) (ω : Ω) : ℝ :=
  ξ (pathProfile η d v l (Set.Icc s t) (ContinuousMap.const ℝ x)) ω

/-- `H` is a solution of (KPZ) on `[s, ∞)` with the noise `ξ` under `P` and initial height
`h` (random, measurable). -/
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
  /-- (KPZ) integrated on `[r, t]`, `s < r ≤ t`, almost surely for every `x`. -/
  equation : ∀ r t, s < r → r ≤ t → ∀ᵐ ω ∂P, ∀ x,
    H t ω x = H r ω x +
      (∫ q in r..t, (Δ (H q ω : Plane → ℝ) x + ‖fderiv ℝ (H q ω) x‖ ^ 2
        - pairPotential η d v 0) / 2) + noiseField η d v ξ r t x ω
end


/-! ### The smoothed height and stationary laws -/
/-- The smoothed height `F_s(H, x) = log ∫ p_s(x - y) e^{H(y)} dy` ((1.6) for `ν = e^H dx`). -/
def smoothedHeight (s : ℝ) (H : Plane → ℝ) (x : Plane) : ℝ :=
  Real.log (∫ y, heatKernel s (x - y) * Real.exp (H y))

section
variable (η : Mollifier) (d v : ℝ)
/-- `μ` is a stationary law of (KPZ) on `𝕋_l` modulo constants. -/
def IsStationaryLaw (l : ℝ≥0∞) (μ : Measure Height) : Prop :=
  IsProbabilityMeasure μ ∧ (∀ᵐ h : Height ∂μ, IsPeriodic l h ∧ cellMean l h = 0) ∧
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
  ∀ H₀ : Ω → Height, Measurable H₀ → P.map H₀ = μ →
    Indep (MeasurableSpace.comap H₀ inferInstance) (noiseSigma ξ (Set.Ici 0 ×ˢ Set.univ)) P →
  ∀ t : ℝ, 0 < t → P.map (fun ω => center l (flow η d v ξ 0 t (H₀ ω) ω)) = μ

/-- `H` is a stationary solution of (KPZ) on all of `ℝ` with the noise `ξ` under `P`,
normalised by `⟨H_0⟩ = 0`. -/
structure IsStationarySolution {l : ℝ≥0∞} {Ω : Type*} [MeasurableSpace Ω]
    (ξ : NoiseSpace l → Ω → ℝ) (P : Measure Ω) (H : ℝ → Ω → Height) : Prop where
  /-- Each `H_t` is a random variable. -/
  measurable : ∀ t, Measurable (H t)
  /-- `H` solves (KPZ) from every time `-n`. -/
  solves : ∀ n : ℕ, IsKPZSolution η d v ξ P (-(n : ℝ)) (H (-(n : ℝ))) H
  /-- The centred height has a stationary law at every time. -/
  law : ∀ t, IsStationaryLaw η d v l (P.map fun ω => center l (H t ω))
  /-- The centred height at time `t` is almost surely a function of the noise at times `≤ t`. -/
  past : ∀ t, ∃ φ : Ω → Height,
    Measurable[noiseSigma ξ (Set.Iic t ×ˢ Set.univ)] φ ∧ (fun ω => center l (H t ω)) =ᵐ[P] φ
  /-- The flow carries `H_s` to `H_t`. -/
  flow : ∀ s t, s < t → ∀ᵐ ω ∂P, H t ω = KPZChallenges.SHF.flow η d v ξ s t (H s ω) ω
  /-- `⟨H_0⟩ = 0`. -/
  normalised : ∀ᵐ ω ∂P, cellMean l (H 0 ω) = 0
end

/-! ### The measurements of the mollified equation (companion paper, Definition 1.1) -/
section
variable (η : Mollifier) (d v : ℝ) {l : ℝ≥0∞} {Ω : Type*} [MeasurableSpace Ω]
/-- The maximiser `m^x_s(h)`: the measure with density `p_s(x - y) e^{h(y) - F_s(h,x)}`. -/
def maximiser (s : ℝ) (h : Plane → ℝ) (x : Plane) : Measure Plane :=
  volume.withDensity fun y =>
    ENNReal.ofReal (heatKernel s (x - y) * Real.exp (h y - smoothedHeight s h x))

/-- `Var[Φ(H_t) | H_0 = h]`: the variance over the noise of `Φ(flow 0 t h)` at a fixed initial
height `h`. -/
def condVariance (P : Measure Ω) (ξ : NoiseSpace l → Ω → ℝ) (t : ℝ) (Φ : Height → ℝ)
    (h : Height) : ℝ :=
  Var[fun ω => Φ (flow η d v ξ 0 t h ω); P]
end

section
/-- `∫_0^t (ρ_d * p^l_{2(1+r)})(y) dr`, the linear covariance per unit strength of two smoothed
heights; at `t = 1`, `y = 0` the normalisation of the variance. -/
def linearSmoothedCovariance (η : Mollifier) (d : ℝ) (l : ℝ≥0∞) (t : ℝ) (y : Plane) : ℝ :=
  ∫ r in (0 : ℝ)..t, ∫ z,
    rescale d η.autocorr z * periodize l (heatKernel (2 * (1 + r))) (y - z)

/-- The spread `N_R` of the stationary law `μ`, in units of `R` (`d = ε/R`, `l = L/R`):
`(log 2)⁻¹ ∫_1^2 E_μ[∫ |y|²/(2s) m^0_s(h; dy)] ds/s`. -/
def spread (μ : Measure Height) : ℝ :=
  (Real.log 2)⁻¹ * ∫ s in (1 : ℝ)..2,
    (∫ h, ∫ y, ‖y‖ ^ 2 / (2 * s) ∂maximiser s h 0 ∂μ) / s

variable {l : ℝ≥0∞} {Ω : Type*} [MeasurableSpace Ω]
/-- The variance `V_R` in units of `R`: `E_μ[Var[F_1(H_1, 0) | H_0]]` divided by
`∫_0^1 (ρ_d * p^l_{2(1+r)})(0) dr`. -/
def pointVariance (η : Mollifier) (d v : ℝ) (μ : Measure Height) (P : Measure Ω)
    (ξ : NoiseSpace l → Ω → ℝ) : ℝ :=
  (linearSmoothedCovariance η d l 1 0)⁻¹ *
    ∫ h, condVariance η d v P ξ 1 (fun h => smoothedHeight 1 h 0) h ∂μ

/-- The effective noise `Q_R` in units of `R`: `l² E_μ[Var[⟨F_1(H_1, ·)⟩ | H_0]]`. -/
def measuredNoise (η : Mollifier) (d v : ℝ) (μ : Measure Height) (P : Measure Ω)
    (ξ : NoiseSpace l → Ω → ℝ) : ℝ :=
  l.toReal ^ 2 * ∫ h, condVariance η d v P ξ 1 (fun h => cellMean l (smoothedHeight 1 h)) h ∂μ

/-- The coupling `g_R = Q_R/N_R³`. -/
def measuredCoupling (η : Mollifier) (d v : ℝ) (μ : Measure Height) (P : Measure Ω)
    (ξ : NoiseSpace l → Ω → ℝ) : ℝ :=
  measuredNoise η d v μ P ξ / spread μ ^ 3
end

/-! ### The critical window (Section 1.1) -/
section
open Real
/-- `I_ρ = ∬ ρ(x) ρ(x') log|x - x'| dx dx'` with `ρ = η * η̌ = η * η` (1.4). -/
def interactionLog (η : Mollifier) : ℝ :=
  ∫ x : Plane, ∫ x' : Plane, η.autocorr x * η.autocorr x' * Real.log ‖x - x'‖

/-- `c_ρ = 2(γ_E - log 2 + I_ρ)` (1.4). -/
def tuningConst (η : Mollifier) : ℝ :=
  2 * (eulerMascheroniConstant - Real.log 2 + interactionLog η)

/-- `θ_* = -c_ρ` (1.5). -/
def thetaStar (η : Mollifier) : ℝ := -tuningConst η

/-- `R_*(θ) = e^{(θ_* - θ)/2}` (1.5). -/
def unitLength (η : Mollifier) (θ : ℝ) : ℝ := Real.exp ((thetaStar η - θ) / 2)

/-- The intrinsic length `R̄ = 2 e^{-γ_E} e^{-θ/2}`. -/
def scatteringLength (θ : ℝ) : ℝ :=
  2 * Real.exp (-eulerMascheroniConstant) * Real.exp (-θ / 2)

/-- The length `R_* = ε e^{2π/v}` (1.3) of the equation with cutoff `ε` and strength `v`. -/
def lengthOf (ε v : ℝ) : ℝ := ε * Real.exp (2 * π / v)

/-- The cutoff `e^{-2π/v}` of the equation in units of `R_*` (Section 2), for which `R_* = 1`. -/
def refCutoff (v : ℝ) : ℝ := Real.exp (-(2 * π / v))

/-- The running coupling `u_R = 2π / log(R̄/R)` of Theorem B. -/
def runningCoupling (θ R : ℝ) : ℝ := 2 * π / Real.log (scatteringLength θ / R)
end

/-! ### Random flows and convergence in law (Section 2) -/
/-- A random flow on `Ω`: a measure `Z s t ω` on pairs of points `(x, y)`, for times `s < t`
(the values at `s ≥ t` are not used). -/
abbrev Flow (Ω : Type*) := ℝ → ℝ → Ω → Measure (Plane × Plane)

/-- The pairing `Z_{s,t}(f) = ∫ f dZ_{s,t}` with a compactly supported continuous `f`. -/
def pairing {Ω : Type*} (Z : Flow Ω) (s t : ℝ) (f : C_c(Plane × Plane, ℝ)) (ω : Ω) : ℝ :=
  ∫ z, f z ∂(Z s t ω)

/-- A random flow: each `Z s t` is measurable (for the σ-algebra of the evaluations `μ ↦ μ B`),
and `Z s t ω` is locally finite for `s < t`. -/
structure IsRandomFlow {Ω : Type*} [MeasurableSpace Ω] (Z : Flow Ω) : Prop where
  /-- Each `Z s t` is a random measure. -/
  measurable : ∀ s t, Measurable (Z s t)
  /-- `Z s t ω` is locally finite for `s < t`. -/
  locallyFinite : ∀ s t, s < t → ∀ ω, IsLocallyFiniteMeasure (Z s t ω)

/-- The tests of a flow: times `s < t` and `f ∈ C_c(ℝ² × ℝ²)`. -/
def FlowTest : Type := {q : ℝ × ℝ × C_c(Plane × Plane, ℝ) // q.1 < q.2.1}

/-- All pairings of a flow, indexed by `FlowTest`. -/
def flowPairings {Ω : Type*} (Z : Flow Ω) (q : FlowTest) (ω : Ω) : ℝ :=
  pairing Z q.1.1 q.1.2.1 q.1.2.2 ω

/-- Convergence in finite-dimensional law of real families indexed by `J`: for every finite list
`j_1, …, j_n` of indices the random vectors converge in law. -/
def FddTendsto {J : Type*} {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    (P : ∀ k, Measure (Ω k)) [∀ k, IsProbabilityMeasure (P k)] (X : ∀ k, J → Ω k → ℝ)
    {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (Y : J → Ω' → ℝ) : Prop :=
  ∀ (n : ℕ) (j : Fin n → J),
    TendstoInDistribution (fun k ω i => X k (j i) ω) atTop (fun ω i => Y (j i) ω) P P'

/-- Convergence in law of random flows: of all finite families of pairings. -/
def FlowTendsto {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    (P : ∀ k, Measure (Ω k)) [∀ k, IsProbabilityMeasure (P k)] (Z : ∀ k, Flow (Ω k))
    {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (Z' : Flow Ω') : Prop :=
  FddTendsto P (fun k => flowPairings (Z k)) P' (flowPairings Z')

/-- The flow read in the unit of length `1/a`:
`(dilate a Z)_{s,t}(f) = a² Z_{s/a², t/a²}(f(a ·))`. -/
def dilate {Ω : Type*} (a : ℝ) (Z : Flow Ω) : Flow Ω := fun s t ω =>
  ENNReal.ofReal (a ^ 2) •
    (Z (s / a ^ 2) (t / a ^ 2) ω).map (fun z : Plane × Plane => (a • z.1, a • z.2))

/-- The flow translated in time and space: `(Z_{s+τ, t+τ})` read at `(x + e, y + e)`. -/
def translate {Ω : Type*} (τ : ℝ) (e : Plane) (Z : Flow Ω) : Flow Ω := fun s t ω =>
  (Z (s + τ) (t + τ) ω).map (fun z : Plane × Plane => (z.1 - e, z.2 - e))

/-- The image of a flow under a linear isometry `A`: `(x, y) ↦ (A x, A y)`. -/
def rotate {Ω : Type*} (A : Plane ≃ₗᵢ[ℝ] Plane) (Z : Flow Ω) : Flow Ω := fun s t ω =>
  (Z s t ω).map (fun z : Plane × Plane => (A z.1, A z.2))

/-! ### The kernels of the equation and of a flow -/
section
variable {l : ℝ≥0∞} {Ω : Type*} [MeasurableSpace Ω]
/-- The kernels `𝒵_{s,t}(x,y) dx dy = Π^{[s,t]}_{s,t}(x,y) dx dy` of the mollified equation with
cutoff `d` and strength `v` (Section 2; on a torus, not summed over the periods). -/
def kernelFlow (η : Mollifier) (d v : ℝ) (ξ : NoiseSpace l → Ω → ℝ) : Flow Ω := fun s t ω =>
  (volume : Measure (Plane × Plane)).withDensity fun z =>
    transitionKernel η d v ξ (Set.Icc s t) s t z.1 z.2 ω

/-- The smoothed kernel `K^{Z,b}_{s,t}(x,y) = ∬ p_b(x'-x) p_b(y-y') Z_{s+b,t-b}(dx',dy')` of a
flow (1.8); `p_{t-s}(y-x)` if `t - s ≤ 2b`. -/
def flowKernel (Z : Flow Ω) (b s t : ℝ) (x y : Plane) (ω : Ω) : ℝ≥0∞ :=
  if s + 2 * b < t then
    ∫⁻ z, ENNReal.ofReal (heatKernel b (z.1 - x) * heatKernel b (y - z.2)) ∂(Z (s + b) (t - b) ω)
  else ENNReal.ofReal (heatKernel (t - s) (y - x))

/-- The gain `G^{Z,b}_{s,t}(x,y) = log(K^{Z,b}_{s,t}(x,y)/p_{t-s}(y-x))` (1.8). -/
def flowGain (Z : Flow Ω) (b s t : ℝ) (x y : Plane) (ω : Ω) : ℝ :=
  Real.log ((flowKernel Z b s t x y ω).toReal / heatKernel (t - s) (y - x))

/-- The size `1 + Var[G^{Z,b}_{0,T}(0,0)]^{1/2}` for `T > 2b`, and `1` for `T ≤ 2b`; with
`b = R_*(θ)²` it is `A_θ(T)` of (1.9). -/
def flowSize (P : Measure Ω) (Z : Flow Ω) (b T : ℝ) : ℝ :=
  if 2 * b < T then 1 + Real.sqrt (variance (flowGain Z b 0 T 0 0) P) else 1
end

/-! ### Limit points of the kernels: the flow `Z^θ` -/
/-- A sequence of probability spaces carrying regular white noises of the plane. -/
structure NoiseSequence where
  /-- The sample spaces. -/
  Ω : ℕ → Type
  /-- Their σ-algebras. -/
  m : ∀ k, MeasurableSpace (Ω k)
  /-- The probability measures. -/
  P : ∀ k, Measure (Ω k)
  /-- They are probability measures. -/
  prob : ∀ k, IsProbabilityMeasure (P k)
  /-- The white noises of the plane. -/
  ξ : ∀ k, NoiseSpace ⊤ → Ω k → ℝ
  /-- They are regular white noises. -/
  white : ∀ k, IsRegularWhiteNoise ⊤ (ξ k) (P k)

attribute [instance] NoiseSequence.m NoiseSequence.prob

/-- A sequence of probability spaces carrying regular white noises of the tori of sides
`side k`. -/
structure TorusNoiseSequence (side : ℕ → ℝ≥0∞) where
  /-- The sample spaces. -/
  Ω : ℕ → Type
  /-- Their σ-algebras. -/
  m : ∀ k, MeasurableSpace (Ω k)
  /-- The probability measures. -/
  P : ∀ k, Measure (Ω k)
  /-- They are probability measures. -/
  prob : ∀ k, IsProbabilityMeasure (P k)
  /-- The white noises. -/
  ξ : ∀ k, NoiseSpace (side k) → Ω k → ℝ
  /-- They are regular white noises. -/
  white : ∀ k, IsRegularWhiteNoise (side k) (ξ k) (P k)

attribute [instance] TorusNoiseSequence.m TorusNoiseSequence.prob

/-- Along the cutoffs `ε k` and strengths `v k`, the kernels on the plane converge in law to `Z`,
for some sequence of plane noises. -/
def IsLimitAlong (η : Mollifier) (ε v : ℕ → ℝ) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Z : Flow Ω) : Prop :=
  ∃ N : NoiseSequence, FlowTendsto N.P (fun k => kernelFlow η (ε k) (v k) (N.ξ k)) P Z

/-- Along the strengths `v k`, the kernels of the equation in units of `R_*` converge in law to
`Z`. -/
def IsRefLimitAlong (η : Mollifier) (v : ℕ → ℝ) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Z : Flow Ω) : Prop :=
  IsLimitAlong η (fun k => refCutoff (v k)) v P Z

/-- A limit point in units of `R_*` (the paper's SHF(θ_*)): a random flow that is the limit in
law of the kernels along some strengths `v k → 0`. -/
def IsRefLimitPoint (η : Mollifier) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Z : Flow Ω) : Prop :=
  IsRandomFlow Z ∧ ∃ v : ℕ → ℝ, (∀ k, 0 < v k) ∧ Tendsto v atTop (𝓝 0) ∧
    IsRefLimitAlong η v P Z

/-- A limit point of parameter `θ` (the paper's SHF(θ)): the dilation by `R_*(θ)` of a
limit point in units of `R_*` on the same space. -/
def IsLimitPoint (η : Mollifier) (θ : ℝ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Z : Flow Ω) : Prop :=
  ∃ Z₀ : Flow Ω, IsRefLimitPoint η P Z₀ ∧ Z = dilate (unitLength η θ) Z₀

/-- Two families indexed by `J` have the same finite-dimensional laws. -/
def SameFddLaw {J E : Type*} [MeasurableSpace E] {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] (P₁ : Measure Ω₁) (X₁ : J → Ω₁ → E) (P₂ : Measure Ω₂)
    (X₂ : J → Ω₂ → E) : Prop :=
  ∀ (n : ℕ) (j : Fin n → J),
    P₁.map (fun ω (i : Fin n) => X₁ (j i) ω) = P₂.map (fun ω (i : Fin n) => X₂ (j i) ω)

/-! ### Operations on measures (1.6), (1.7) -/
/-- The join `(ν •_ς ζ)(dy) = ∬ ν(dx) p_ς(x' - x) ζ(dx', dy)` (1.7). -/
def heatJoin (ν : Measure Plane) (ς : ℝ) (ζ : Measure (Plane × Plane)) : Measure Plane :=
  (ζ.withDensity fun z => ∫⁻ x, ENNReal.ofReal (heatKernel ς (z.1 - x)) ∂ν).map Prod.snd

/-- `∫ p_b(y - x) ν(dx)`, in `[0, ∞]`. -/
def heatMass (b : ℝ) (ν : Measure Plane) (y : Plane) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (heatKernel b (y - x)) ∂ν

/-- `F_b(ν, y) = log ∫ p_b(y - x) ν(dx)` (1.6). -/
def measureHeight (b : ℝ) (ν : Measure Plane) (y : Plane) : ℝ :=
  Real.log (heatMass b ν y).toReal

/-- `m^y_b(ν; dx) = p_b(y - x) ν(dx) / ∫ p_b(y - x') ν(dx')` (1.6). -/
def measureMaximiser (b : ℝ) (ν : Measure Plane) (y : Plane) : Measure Plane :=
  (heatMass b ν y)⁻¹ • ν.withDensity fun x => ENNReal.ofReal (heatKernel b (y - x))

/-- The pairing `ν(g) = ∫ g dν` with a compactly supported continuous test. -/
def measurePairing (ν : Measure Plane) (g : C_c(Plane, ℝ)) : ℝ := ∫ x, g x ∂ν

/-- `ν_ς → μ` vaguely in probability along `F`: `ν_ς(g) → μ(g)` in probability for every
`g ∈ C_c(ℝ²)`. -/
def VagueTendstoInProbability {ι Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ν : ι → Ω → Measure Plane) (F : Filter ι) (μ : Ω → Measure Plane) : Prop :=
  ∀ g : C_c(Plane, ℝ),
    TendstoInMeasure P (fun i ω => measurePairing (ν i ω) g) F (fun ω => measurePairing (μ ω) g)

/-- The measure recentred at `z`: the image of `ν` under `x ↦ x - z`. -/
def recenter (z : Plane) (ν : Measure Plane) : Measure Plane :=
  ν.map fun x => x - z

/-! ### The data of Theorem A (Section 4) -/
/-- The data of Theorem A for the length `R = R_*(θ)`: cutoffs `ε_k → 0`, sides `L_k → ∞`,
strengths with `ε_k e^{2π/v_k} = R`, regular white noises of the tori `𝕋_{L_k}`, and stationary
solutions `H^{(k)}` of (KPZ) with the parameters `(ε_k, v_k)`. -/
structure StationarySequence (η : Mollifier) (R : ℝ) where
  /-- The cutoffs `ε_k`. -/
  eps : ℕ → ℝ
  /-- The strengths `v_k`. -/
  v : ℕ → ℝ
  /-- The sides `L_k` of the tori. -/
  side : ℕ → ℝ
  /-- `ε_k > 0`. -/
  eps_pos : ∀ k, 0 < eps k
  /-- `v_k > 0`. -/
  v_pos : ∀ k, 0 < v k
  /-- `ε_k → 0`. -/
  tendsto_eps : Tendsto eps atTop (𝓝 0)
  /-- `L_k → ∞`. -/
  tendsto_side : Tendsto side atTop atTop
  /-- `ε_k e^{2π/v_k} = R`. -/
  length_eq : ∀ k, lengthOf (eps k) (v k) = R
  /-- The sample spaces. -/
  Ω : ℕ → Type
  /-- Their σ-algebras. -/
  m : ∀ k, MeasurableSpace (Ω k)
  /-- The probability measures. -/
  P : ∀ k, Measure (Ω k)
  /-- They are probability measures. -/
  prob : ∀ k, IsProbabilityMeasure (P k)
  /-- The white noises of the tori of sides `L_k`. -/
  ξ : ∀ k, NoiseSpace (ENNReal.ofReal (side k)) → Ω k → ℝ
  /-- They are regular white noises. -/
  white : ∀ k, IsRegularWhiteNoise (ENNReal.ofReal (side k)) (ξ k) (P k)
  /-- The stationary heights. -/
  H : ∀ k, ℝ → Ω k → Height
  /-- They are stationary solutions. -/
  stationary : ∀ k, IsStationarySolution η (eps k) (v k) (ξ k) (P k) (H k)

attribute [instance] StationarySequence.m StationarySequence.prob

/-- The measure `exp(H_t(x) - F_{R²}(H_0, 0)) dx` of a height process `H` (Theorem A). -/
def heightMeasure {Ω : Type*} (H : ℝ → Ω → Height) (R t : ℝ) (ω : Ω) : Measure Plane :=
  volume.withDensity fun x =>
    ENNReal.ofReal (Real.exp (H t ω x - smoothedHeight (R ^ 2) (H 0 ω) 0))

/-- `ν^{(k)}_t(dx) = exp(H^{(k)}_t(x) - F_{R²}(H^{(k)}_0, 0)) dx` (Theorem A). -/
def StationarySequence.measure {η : Mollifier} {R : ℝ} (S : StationarySequence η R) (k : ℕ)
    (t : ℝ) (ω : S.Ω k) : Measure Plane :=
  heightMeasure (S.H k) R t ω

/-- The data of Corollary 4.2: for each `k`, a second white noise of the torus independent of the
first, which drives the second future from `H^{(k)}_0`. -/
structure TwoFutureSequence (η : Mollifier) (R : ℝ) extends StationarySequence η R where
  /-- The second noises. -/
  ξ' : ∀ k, NoiseSpace (ENNReal.ofReal (side k)) → Ω k → ℝ
  /-- They are regular white noises. -/
  white' : ∀ k, IsRegularWhiteNoise (ENNReal.ofReal (side k)) (ξ' k) (P k)
  /-- They are independent of the first noises. -/
  indep' : ∀ k, Indep (noiseSigma (ξ' k) Set.univ) (noiseSigma (ξ k) Set.univ) (P k)

/-- The second future `H^{(k),2}_t`: `H^{(k)}_t` for `t ≤ 0`, and the solution from `H^{(k)}_0`
driven by the second noise for `t > 0`. -/
def TwoFutureSequence.H2 {η : Mollifier} {R : ℝ} (S : TwoFutureSequence η R) (k : ℕ) (t : ℝ)
    (ω : S.Ω k) : Height :=
  open Classical in
  if t ≤ 0 then S.H k t ω else flow η (S.eps k) (S.v k) (S.ξ' k) 0 t (S.H k 0 ω) ω

/-- The torus kernels `𝒵^{(k)}` of the `k`-th equation (not summed over the periods). -/
def StationarySequence.kernels {η : Mollifier} {R : ℝ} (S : StationarySequence η R) (k : ℕ) :
    Flow (S.Ω k) :=
  kernelFlow η (S.eps k) (S.v k) (S.ξ k)

/-- The flow tests at nonnegative times `0 ≤ s < t`. -/
def FlowTestNonneg : Type := {q : FlowTest // 0 ≤ q.1.1}

/-- The observables of Theorem A(iii): measure pairings `ν_t(g)`, heat masses
`∫ p_b(y - x) ν_t(dx)` (`t ≥ 0`), and flow pairings at times `0 ≤ s < t`. -/
abbrev StationaryObs : Type :=
  (ℝ≥0 × C_c(Plane, ℝ)) ⊕ (ℝ≥0 × ℝ × Plane) ⊕ FlowTestNonneg

/-- The values of the observables `StationaryObs` on measures `ν_t` and a flow `Z`. -/
def stationaryObs {Ω : Type*} (ν : ℝ≥0 → Ω → Measure Plane) (Z : Flow Ω) :
    StationaryObs → Ω → ℝ :=
  Sum.elim (fun q ω => measurePairing (ν q.1 ω) q.2)
    (Sum.elim (fun q ω => (heatMass q.2.1 (ν q.1 ω) q.2.2).toReal)
      (fun q ω => flowPairings Z q.1 ω))

/-- An evolution map `Ψ_t(μ, f)`: measurable, and a function of the flow during `(0, t]` (of the
pairings `f q` with `0 < s` and `t_q ≤ t`). -/
structure IsEvolutionMap (Ψ : ℝ≥0 → Measure Plane × (FlowTest → ℝ) → Measure Plane) :
    Prop where
  /-- Each `Ψ_t` is measurable. -/
  measurable : ∀ t, Measurable (Ψ t)
  /-- `Ψ_t` depends only on the flow during `(0, t]`. -/
  local_time : ∀ (t : ℝ≥0) μ (f g : FlowTest → ℝ),
    (∀ q : FlowTest, 0 < q.1.1 → q.1.2.1 ≤ (t : ℝ) → f q = g q) → Ψ t (μ, f) = Ψ t (μ, g)

/-- Along `φ`, the measures and the torus kernels of `S` converge jointly in law to `(ν, Z)`, and
`Z` is a θ-limit point and the limit in law of the plane kernels with the parameters
`(ε_{φ k}, v_{φ k})`. -/
def IsStationaryLimitAlong (η : Mollifier) (θ : ℝ) (S : StationarySequence η (unitLength η θ))
    (φ : ℕ → ℕ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : ℝ≥0 → Ω → Measure Plane) (Z : Flow Ω) : Prop :=
  IsLimitPoint η θ P Z ∧ IsLimitAlong η (S.eps ∘ φ) (S.v ∘ φ) P Z ∧
    FddTendsto (fun k => S.P (φ k))
      (fun k => stationaryObs (fun t => S.measure (φ k) t) (S.kernels (φ k))) P
      (stationaryObs ν Z)

/-- The σ-algebra generated by the flow pairings at the tests in `A`. -/
@[instance_reducible]
def flowSigma {Ω : Type*} (Z : Flow Ω) (A : Set FlowTest) : MeasurableSpace Ω :=
  ⨆ q ∈ A, MeasurableSpace.comap (flowPairings Z q) inferInstance

/-- The σ-algebra generated by a random measure. -/
@[instance_reducible]
def measureSigma {Ω : Type*} (μ : Ω → Measure Plane) : MeasurableSpace Ω :=
  MeasurableSpace.comap μ inferInstance

/-- Two futures of a measure (Definition 1.1): on `(Ω', P')`, a measure `μ₀` with the law of
`ν₀`, two flows `Z1, Z2` with the finite-dimensional laws of `Z`, the three independent, and
`ν^i_t = Ψ_t(μ₀, Z^i)` almost surely. -/
structure IsTwoFutures {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ν₀ : Ω → Measure Plane) (Z : Flow Ω)
    (Ψ : ℝ≥0 → Measure Plane × (FlowTest → ℝ) → Measure Plane)
    {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') (μ₀ : Ω' → Measure Plane)
    (Z1 Z2 : Flow Ω') (ν1 ν2 : ℝ≥0 → Ω' → Measure Plane) : Prop where
  /-- `μ₀` has the law of `ν₀`. -/
  law_start : P'.map μ₀ = P.map ν₀
  /-- `Z1` has the finite-dimensional laws of `Z`. -/
  law_one : SameFddLaw P' (flowPairings Z1) P (flowPairings Z)
  /-- `Z2` has the finite-dimensional laws of `Z`. -/
  law_two : SameFddLaw P' (flowPairings Z2) P (flowPairings Z)
  /-- `Z1` is a random flow. -/
  random_one : IsRandomFlow Z1
  /-- `Z2` is a random flow. -/
  random_two : IsRandomFlow Z2
  /-- `μ₀` is measurable. -/
  measurable_start : Measurable μ₀
  /-- `μ₀` is independent of the two flows. -/
  indep_start : Indep (measureSigma μ₀) (flowSigma Z1 Set.univ ⊔ flowSigma Z2 Set.univ) P'
  /-- The two flows are independent. -/
  indep_flows : Indep (flowSigma Z1 Set.univ) (flowSigma Z2 Set.univ) P'
  /-- `ν^1_t = Ψ_t(μ₀, Z^1)`. -/
  future_one : ∀ t, ν1 t =ᵐ[P'] fun ω => Ψ t (μ₀ ω, fun q => flowPairings Z1 q ω)
  /-- `ν^2_t = Ψ_t(μ₀, Z^2)`. -/
  future_two : ∀ t, ν2 t =ᵐ[P'] fun ω => Ψ t (μ₀ ω, fun q => flowPairings Z2 q ω)

/-! ### The measurements of Definition 1.1 -/
section
variable {Ω : Type*} [MeasurableSpace Ω]
/-- `𝒩_R = (log 2)⁻¹ ∫_{R²}^{2R²} E[∫ |y|²/(2s) m^0_s(ν₀; dy)] ds/s` in `[0, ∞]`. -/
def limitSpreadENN (P : Measure Ω) (ν₀ : Ω → Measure Plane) (R : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.log 2)⁻¹ * ∫⁻ s in Set.Icc (R ^ 2) (2 * R ^ 2),
    (∫⁻ ω, ∫⁻ y, ENNReal.ofReal (‖y‖ ^ 2 / (2 * s)) ∂(measureMaximiser s (ν₀ ω) 0) ∂P) /
      ENNReal.ofReal s

/-- `𝒩_R` as a real number. -/
def limitSpread (P : Measure Ω) (ν₀ : Ω → Measure Plane) (R : ℝ) : ℝ :=
  (limitSpreadENN P ν₀ R).toReal

/-- `κ_T(y) = ½ E[(F_T(ν1,0) - F_T(ν2,0))(F_T(ν1,y) - F_T(ν2,y))]` for the measures `ν^i` of two
futures at the time `T`. -/
def futureCovariance (P : Measure Ω) (ν1 ν2 : Ω → Measure Plane) (T : ℝ) (y : Plane) : ℝ :=
  (1 / 2) * ∫ ω, (measureHeight T (ν1 ω) 0 - measureHeight T (ν2 ω) 0) *
    (measureHeight T (ν1 ω) y - measureHeight T (ν2 ω) y) ∂P

/-- `𝒱_R = (4π/log 2) κ_{R²}(0)`, for the measures of two futures at the time `R²`. -/
def limitVariance (P : Measure Ω) (ν1 ν2 : Ω → Measure Plane) (R : ℝ) : ℝ :=
  4 * Real.pi / Real.log 2 * futureCovariance P ν1 ν2 (R ^ 2) 0

/-- `𝒬_R = R⁻² ∫ κ_{R²}(y) dy`, for the measures of two futures at the time `R²`. -/
def limitNoise (P : Measure Ω) (ν1 ν2 : Ω → Measure Plane) (R : ℝ) : ℝ :=
  (R ^ 2)⁻¹ * ∫ y, futureCovariance P ν1 ν2 (R ^ 2) y

/-- `g_R = 𝒬_R/𝒩_R³`. -/
def limitCoupling (P : Measure Ω) (ν₀ ν1 ν2 : Ω → Measure Plane) (R : ℝ) : ℝ :=
  limitNoise P ν1 ν2 R / limitSpread P ν₀ R ^ 3

/-- `κ_T(y) = E[Cov[F_T(H_T, 0), F_T(H_T, y) | H_0]]` for the mollified equation with
`H_0 ∼ μ` (Section 5), by polarisation: `Cov[X, Y] = (Var[X + Y] - Var[X - Y])/4`. -/
def prelimitCovariance (η : Mollifier) (d v : ℝ) {l : ℝ≥0∞} (μ : Measure Height)
    (P : Measure Ω) (ξ : NoiseSpace l → Ω → ℝ) (T : ℝ) (y : Plane) : ℝ :=
  ∫ h, (condVariance η d v P ξ T (fun h' => smoothedHeight T h' 0 + smoothedHeight T h' y) h -
    condVariance η d v P ξ T (fun h' => smoothedHeight T h' 0 - smoothedHeight T h' y) h) / 4 ∂μ
end

/-! ### Theorem A -/
/-- The measures `ν_t` divided by `∫ p_{R²}(z - x) ν_s(dx)`, shifted by `s` in time and recentred
at `z`. -/
def shiftedMeasures {Ω : Type*} (R : ℝ) (s : ℝ≥0) (z : Plane) (ν : ℝ≥0 → Ω → Measure Plane) :
    ℝ≥0 → Ω → Measure Plane := fun t ω =>
  (heatMass (R ^ 2) (ν s ω) z)⁻¹ • recenter z (ν (s + t) ω)

/-- The conclusions of Theorem A (i)-(iii) and of Proposition 4.1 (iii)-(vii) for limit data
`(ν, Z, Ψ)` along the subsequence `φ`: convergence (iii); measurability; independence of `ν_0`
and `Z`; the evolution map `ν_t = Ψ_t(ν_0, Z)` and the evolution `ν_s •_ς Z_{s+ς,t} → ν_t` (and
`ν_s •_ς Z_{s,t} → ν_t`) vaguely in probability as `ς ↓ 0` (i); independence of the past measures
and the future flow (i); stationarity modulo scalars (ii); the symmetries: translations, and the
linear isometries mapping `ℤ²` into itself. -/
def StationaryConclusions (η : Mollifier) (θ : ℝ) (S : StationarySequence η (unitLength η θ))
    (φ : ℕ → ℕ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : ℝ≥0 → Ω → Measure Plane) (Z : Flow Ω)
    (Ψ : ℝ≥0 → Measure Plane × (FlowTest → ℝ) → Measure Plane) : Prop :=
  IsStationaryLimitAlong η θ S φ P ν Z ∧
  (∀ t, Measurable (ν t)) ∧
  Indep (measureSigma (ν 0)) (flowSigma Z Set.univ) P ∧
  IsEvolutionMap Ψ ∧
  (∀ t, ν t =ᵐ[P] fun ω => Ψ t (ν 0 ω, fun q => flowPairings Z q ω)) ∧
  (∀ s t : ℝ≥0, s < t →
    VagueTendstoInProbability P (fun ς ω => heatJoin (ν s ω) ς (Z (s + ς) t ω)) (𝓝[>] 0)
      (ν t) ∧
    VagueTendstoInProbability P (fun ς ω => heatJoin (ν s ω) ς (Z s t ω)) (𝓝[>] 0) (ν t)) ∧
  (∀ s : ℝ≥0, Indep (⨆ u ≤ s, measureSigma (ν u)) (flowSigma Z {q | (s : ℝ) ≤ q.1.1}) P) ∧
  (∀ s : ℝ≥0, SameFddLaw P (stationaryObs (shiftedMeasures (unitLength η θ) s 0 ν)
      (translate s 0 Z)) P (stationaryObs ν Z)) ∧
  (∀ z : Plane, SameFddLaw P (stationaryObs (shiftedMeasures (unitLength η θ) 0 z ν)
      (translate 0 z Z)) P (stationaryObs ν Z)) ∧
  (∀ A : Plane ≃ₗᵢ[ℝ] Plane, (∀ x ∈ lattice 1, A x ∈ lattice 1) →
    SameFddLaw P (stationaryObs (fun t ω => (ν t ω).map A) (rotate A Z)) P (stationaryObs ν Z))

/-- Tightness of the laws of `ν^{(k)}_0` for the vague topology, as tightness of the masses of
compact sets. -/
def StationarySequence.Tight {η : Mollifier} {R : ℝ} (S : StationarySequence η R) : Prop :=
  ∀ K : Set Plane, IsCompact K → ∀ δ : ℝ, 0 < δ → ∃ M : ℝ, ∀ k,
    S.P k {ω | ENNReal.ofReal M < S.measure k 0 ω K} ≤ ENNReal.ofReal δ

/-- **Theorem A (A stationary measure).** For every `θ` and data `ε_k → 0`, `L_k → ∞`,
`ε_k e^{2π/v_k} = R_*(θ)`, stationary heights `H^{(k)}` on `𝕋_{L_k}` and
`ν^{(k)}_t = exp(H^{(k)}_t - F_{R_*²}(H^{(k)}_0, 0)) dx`: the laws of `ν^{(k)}_0` are tight, and
every subsequence has a further subsequence along which there are, on one probability space,
measures `ν_t` and a θ-limit point `Z` with (i)-(iii), the symmetries, and the evolution map `Ψ`.
(The paper: along every subsequence along which `ν^{(k)}_0` converges; with the flow a limit
point, a further subsequence is needed for the kernels to converge.) -/
def TheoremA.Stmt : Prop :=
  ∀ (η : Mollifier) (θ : ℝ) (S : StationarySequence η (unitLength η θ)),
    S.Tight ∧
    ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (ν : ℝ≥0 → Ω → Measure Plane) (Z : Flow Ω)
        (Ψ : ℝ≥0 → Measure Plane × (FlowTest → ℝ) → Measure Plane),
        StationaryConclusions η θ S (φ ∘ ψ) P ν Z Ψ

/-- **Theorem A, last sentence (regularity; Proposition 4.1(i)-(ii)).** For all limit data of
Theorem A at any `θ`, with `R = R_*(θ)`: `∫ p_{R²} dν_0 = 1` and almost surely
`0 < ∫ p_b(y - x) ν_t(dx) < ∞` for all `b > 0`, `y`; `‖F_b(ν_t, y)‖_p ≤ C` for
`b ∈ [B⁻¹, B]`, `t ≤ B`, `|y| ≤ B`; and, at `θ = θ_*`,
`‖sup_{|x| ≤ q} |F_1(ν_0, x)|‖_p ≤ C(p) q^{3/4}` for `q ≥ 1`. The constants depend on `η`, `θ`
and the parameters named, and serve every limit point. -/
def Stationary.partRegularity.Stmt : Prop :=
  ∀ (η : Mollifier) (θ : ℝ),
  (∀ (S : StationarySequence η (unitLength η θ)) (φ : ℕ → ℕ), StrictMono φ →
    ∀ (Ω : Type) [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : ℝ≥0 → Ω → Measure Plane) (Z : Flow Ω) Ψ,
    StationaryConclusions η θ S φ P ν Z Ψ →
    (∀ᵐ ω ∂P, heatMass (unitLength η θ ^ 2) (ν 0 ω) 0 = 1) ∧
    ∀ t, ∀ᵐ ω ∂P, ∀ b : ℝ, 0 < b → ∀ y : Plane,
      0 < heatMass b (ν t ω) y ∧ heatMass b (ν t ω) y < ⊤) ∧
  (∀ B p : ℝ, 1 ≤ B → 1 ≤ p → ∃ C : ℝ,
    ∀ (S : StationarySequence η (unitLength η θ)) (φ : ℕ → ℕ), StrictMono φ →
      ∀ (Ω : Type) [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P] (ν : ℝ≥0 → Ω → Measure Plane) (Z : Flow Ω) Ψ,
      StationaryConclusions η θ S φ P ν Z Ψ →
      ∀ (b : ℝ) (t : ℝ≥0) (y : Plane), B⁻¹ ≤ b → b ≤ B → (t : ℝ) ≤ B → ‖y‖ ≤ B →
        eLpNorm (fun ω => measureHeight b (ν t ω) y) (ENNReal.ofReal p) P ≤ ENNReal.ofReal C) ∧
  (∀ p : ℝ, 1 ≤ p → ∃ C : ℝ,
    ∀ (S : StationarySequence η (unitLength η θ)) (φ : ℕ → ℕ), StrictMono φ →
      ∀ (Ω : Type) [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P] (ν : ℝ≥0 → Ω → Measure Plane) (Z : Flow Ω) Ψ,
      StationaryConclusions η θ S φ P ν Z Ψ → θ = thetaStar η →
      ∀ q : ℝ, 1 ≤ q → ∃ M : Ω → ℝ,
        (∀ᵐ ω ∂P, ∀ x : Plane, ‖x‖ ≤ q → |measureHeight 1 (ν 0 ω) x| ≤ M ω) ∧
        eLpNorm M (ENNReal.ofReal p) P ≤ ENNReal.ofReal (C * q ^ (3 / 4 : ℝ)))

/-! ### Theorem B -/
/-- The conclusions of Corollary 4.2 (two futures) for limit data `(ν1, ν2, Z1, Z2, Ψ)` along
`φ`: those of Theorem A for the first future, `IsTwoFutures` (`ν_0, Z^1, Z^2` independent,
`ν^i_t = Ψ_t(ν_0, Z^i)`), and the joint convergence in law of the two prelimit futures with
their torus kernels. -/
def TwoFutureConclusions (η : Mollifier) (θ : ℝ) (S : TwoFutureSequence η (unitLength η θ))
    (φ : ℕ → ℕ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ν1 ν2 : ℝ≥0 → Ω → Measure Plane) (Z1 Z2 : Flow Ω)
    (Ψ : ℝ≥0 → Measure Plane × (FlowTest → ℝ) → Measure Plane) : Prop :=
  StationaryConclusions η θ S.toStationarySequence φ P ν1 Z1 Ψ ∧
  IsTwoFutures P (ν1 0) Z1 Ψ P (ν1 0) Z1 Z2 ν1 ν2 ∧
  (∀ᵐ ω ∂P, ν2 0 ω = ν1 0 ω) ∧
  FddTendsto (fun k => S.P (φ k))
    (fun k => Sum.elim
      (stationaryObs (fun t => S.measure (φ k) t) (S.kernels (φ k)))
      (stationaryObs (fun t => heightMeasure (S.H2 (φ k)) (unitLength η θ) t)
        (kernelFlow η (S.eps (φ k)) (S.v (φ k)) (S.ξ' (φ k)))))
    P (Sum.elim (stationaryObs ν1 Z1) (stationaryObs ν2 Z2))

/-- The measurements of the mollified equation at the radius `R` (in units of `R`: cutoff
`ε_k/R`, side `L_k/R`, observation time `1`) converge to those of Definition 1.1 along `φ`, for
every choice of the stationary laws `μ_k` and of torus noises: `𝒩`, `κ_T(y)` (every `y`), `𝒱`,
`𝒬` and `g`. -/
def MeasurementsConverge {η : Mollifier} {R₀ : ℝ} (S : StationarySequence η R₀) (φ : ℕ → ℕ)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ν1 ν2 : ℝ≥0 → Ω → Measure Plane)
    (R : ℝ) : Prop :=
  ∀ (μ : ℕ → Measure Height),
    (∀ k, IsStationaryLaw η (S.eps (φ k) / R) (S.v (φ k))
      (ENNReal.ofReal (S.side (φ k) / R)) (μ k)) →
  ∀ N : TorusNoiseSequence (fun k => ENNReal.ofReal (S.side (φ k) / R)),
    let T := (R ^ 2).toNNReal
    Tendsto (fun k => spread (μ k)) atTop (𝓝 (limitSpread P (ν1 0) R)) ∧
    (∀ y : Plane, Tendsto (fun k => prelimitCovariance η (S.eps (φ k) / R) (S.v (φ k)) (μ k)
        (N.P k) (N.ξ k) 1 (R⁻¹ • y)) atTop (𝓝 (futureCovariance P (ν1 T) (ν2 T) (R ^ 2) y))) ∧
    Tendsto (fun k => pointVariance η (S.eps (φ k) / R) (S.v (φ k)) (μ k) (N.P k)
      (N.ξ k)) atTop (𝓝 (limitVariance P (ν1 T) (ν2 T) R)) ∧
    Tendsto (fun k => measuredNoise η (S.eps (φ k) / R) (S.v (φ k)) (μ k) (N.P k)
      (N.ξ k)) atTop (𝓝 (limitNoise P (ν1 T) (ν2 T) R)) ∧
    Tendsto (fun k => measuredCoupling η (S.eps (φ k) / R) (S.v (φ k)) (μ k) (N.P k)
      (N.ξ k)) atTop (𝓝 (limitCoupling P (ν1 0) (ν1 T) (ν2 T) R))

/-- **Theorem B (Weak and strong coupling).** There are `u⋆ > 0`, `𝔠₀, 𝔠₁` and `C`, depending only
on `η`, such that for every `θ` and every two-future limit of Corollary 4.2, with
`R̄ = 2e^{-γ_E}e^{-θ/2}`, `u_R = 2π/log(R̄/R)`, `R_e = R̄ e^{-2π/u⋆}` and `A = A_θ(R²)` read from
the flow `Z^1`:
(i) for every `R > 0` the measurements are finite (`𝒩_R < ∞`, the covariances integrable),
`𝒩_R ≥ 1`, `g_R > 0`, and they are the limits along the subsequence of the measurements of the
mollified equation;
(ii) for `0 < R ≤ R_e`: (1.10), (1.11), and (1.12) for `R₀ > 0`, integers `i < j` with
`2^j R₀ ≤ R_e`;
(iii) for `R ≥ R_e`: `C⁻¹ ≤ 𝒩_R/A, 𝒱_R/A², 𝒬_R/A³, g_R ≤ C`;
(iv) for every `R > 0`: `|1/g_R - ((2π)⁻¹ log(R̄/R))_+| ≤ C`. -/
def TheoremB.Stmt : Prop :=
  ∀ η : Mollifier, ∃ uStar c₀ c₁ C : ℝ, 0 < uStar ∧ 0 < C ∧
  ∀ (θ : ℝ) (S : TwoFutureSequence η (unitLength η θ)) (φ : ℕ → ℕ), StrictMono φ →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ν1 ν2 : ℝ≥0 → Ω → Measure Plane) (Z1 Z2 : Flow Ω) Ψ,
    TwoFutureConclusions η θ S φ P ν1 ν2 Z1 Z2 Ψ →
    let Rbar := scatteringLength θ
    let u : ℝ → ℝ := runningCoupling θ
    let Re := Rbar * Real.exp (-(2 * Real.pi / uStar))
    let T : ℝ → ℝ≥0 := fun R => (R ^ 2).toNNReal
    let N : ℝ → ℝ := fun R => limitSpread P (ν1 0) R
    let V : ℝ → ℝ := fun R => limitVariance P (ν1 (T R)) (ν2 (T R)) R
    let Q : ℝ → ℝ := fun R => limitNoise P (ν1 (T R)) (ν2 (T R)) R
    let g : ℝ → ℝ := fun R => limitCoupling P (ν1 0) (ν1 (T R)) (ν2 (T R)) R
    -- (i)
    (∀ R : ℝ, 0 < R →
      limitSpreadENN P (ν1 0) R < ⊤ ∧
      (∀ y : Plane, Integrable (fun ω => (measureHeight (R ^ 2) (ν1 (T R) ω) 0 -
          measureHeight (R ^ 2) (ν2 (T R) ω) 0) * (measureHeight (R ^ 2) (ν1 (T R) ω) y -
          measureHeight (R ^ 2) (ν2 (T R) ω) y)) P) ∧
      Integrable (fun y => futureCovariance P (ν1 (T R)) (ν2 (T R)) (R ^ 2) y) ∧
      1 ≤ N R ∧ 0 < g R ∧
      MeasurementsConverge S.toStationarySequence φ P ν1 ν2 R) ∧
    -- (ii)
    (∀ R : ℝ, 0 < R → R ≤ Re →
      |N R - 1| ≤ C * u R ∧ |V R - u R| + |Q R - u R| ≤ C * u R ^ 2 ∧
      |1 / g R - 1 / u R - c₀ - c₁ * u R| ≤ C * u R ^ 2) ∧
    (∀ (R₀ : ℝ) (i j : ℤ), 0 < R₀ → i < j → (2 : ℝ) ^ j * R₀ ≤ Re →
      ∑ n ∈ Finset.Ico i j,
          |1 / g ((2 : ℝ) ^ (n + 1) * R₀) - 1 / g ((2 : ℝ) ^ n * R₀) + Real.log 2 / (2 * Real.pi)|
        ≤ C * g ((2 : ℝ) ^ j * R₀)) ∧
    -- (iii)
    (∀ R : ℝ, Re ≤ R →
      let A := flowSize P Z1 (unitLength η θ ^ 2) (R ^ 2)
      C⁻¹ ≤ N R / A ∧ N R / A ≤ C ∧ C⁻¹ ≤ V R / A ^ 2 ∧ V R / A ^ 2 ≤ C ∧
      C⁻¹ ≤ Q R / A ^ 3 ∧ Q R / A ^ 3 ≤ C ∧ C⁻¹ ≤ g R ∧ g R ≤ C) ∧
    -- (iv)
    ∀ R : ℝ, 0 < R → |1 / g R - max ((2 * Real.pi)⁻¹ * Real.log (Rbar / R)) 0| ≤ C

/-- **Theorem A.** -/
theorem theoremA : TheoremA.Stmt := by
  sorry

/-- **Theorem A, last sentence**: the regularity of the stationary measures. -/
theorem stationary_partRegularity : Stationary.partRegularity.Stmt := by
  sorry

/-- **Theorem B.** -/
theorem theoremB : TheoremB.Stmt := by
  sorry

end KPZChallenges.SHF
