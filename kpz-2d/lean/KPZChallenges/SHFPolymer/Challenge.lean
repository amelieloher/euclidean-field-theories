module

public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Theorems E and F of the stochastic heat flow paper, stated from Mathlib alone

Armstrong and Loher, *Weak and strong coupling for the critical two-dimensional stochastic heat
flow*: Theorem E (the continuum polymer) and Theorem F (limits of the flow at large times are
strong limits). Theorems A and B are the challenge `SHF`, Theorems C and D the challenge
`SHFFluct`.

The file defines the plane and the torus, white noise, the Feynman–Kac solution of the KPZ
equation with a smooth cutoff and its stationary solutions (as in the companion papers), the
critical window `R_* = ε e^{2π/v}` (Section 1.1), random flows of measures on `ℝ² × ℝ²` and their
convergence in law, the limit points of the kernels (the flow `Z^θ`, see below), the smoothed
kernels and sizes (1.8), (1.9), the polymers of a limit point and of the mollified equation
(Section 7), the rescaled logarithm (1.18) of the flow, and the strong limits of the companion
paper (its Theorem 8.1). The statements are `TheoremE.partLimit.Stmt`, `TheoremE.Stmt` and
`TheoremF.Stmt`; the three theorems at the end of the file assert them. The definitions are copies
of those of the library `KPZ`, which proves the theorems: see `Solution.lean`. References such as
Section 7 and (1.17) are to sections and equations of the paper; (KPZ) is the equation
`dH = ½(ΔH + |∇H|² - v ρ_ε(0)) dt + dW` for `H = log Z`, `Z` the solution of (1.2).

*The flow.* The paper names the flow SHF(θ) of Tsai and uses its uniqueness. Here the flow is
any limit point: a random flow `Z` that is the limit in law of the kernels `𝒵_{s,t}(x,y) dx dy`
of the mollified equation, in units of `R_*`, along some strengths `v_k → 0` (`IsRefLimitPoint`),
read in the unit `R_*(θ)` (`IsLimitPoint`). Every statement holds for every limit point, with the
same constants. Convergence in law of random measures is convergence of the finite-dimensional
laws of their pairings with compactly supported continuous test functions. The polymer of a limit
point is defined by its finite-dimensional integrals (`IsPolymerOf`) instead of through Clark and
Mian's path measure.
-/

@[expose] public noncomputable section

namespace KPZChallenges.SHFPolymer

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal Convolution InnerProductSpace Laplacian CompactlySupported
  BoundedContinuousFunction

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

/-- The mass `M^I_ω = ∫ E^{x,y}_{s,t}[𝒲_{I ∩ [s,t]}(X)] ω(dx, dy)` of an endpoint law on
`[s, t]` with active set `I`, in `[0, ∞]`. -/
def mass (ξ : NoiseSpace l → Ω → ℝ) (I : Set ℝ) (s t : ℝ) (ν : Kernel Ω (Plane × Plane))
    (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ z, ∫⁻ X, ENNReal.ofReal (weight η d v ξ (I ∩ Set.Icc s t) X ω) ∂bridge s t z.1 z.2 ∂ν ω

/-- The two-ended mass `e^{𝔉^l_{s,t}(x,y)} = M^{[s+1,t-1]}_ω` for `ω = δ_{(x,y)}`, in `[0, ∞]`. -/
def twoEndedMass (ξ : NoiseSpace l → Ω → ℝ) (s t : ℝ) (x y : Plane) (ω : Ω) : ℝ≥0∞ :=
  mass η d v ξ (Set.Icc (s + 1) (t - 1)) s t (Kernel.const Ω (Measure.dirac (x, y))) ω

/-- The two-ended height `𝔉^l_{s,t}(x,y) = log M^{[s+1,t-1]}_{δ_{(x,y)}}`, and `0` for
all `(x, y)` at a sample point where the mass is infinite somewhere. So it is continuous in `(x, y)`
at every sample point. -/
def twoEndedHeight (ξ : NoiseSpace l → Ω → ℝ) (s t : ℝ) (x y : Plane) (ω : Ω) : ℝ :=
  open Classical in
  if ∀ x' y', twoEndedMass η d v ξ s t x' y' ω ≠ ⊤ then
    Real.log (twoEndedMass η d v ξ s t x y ω).toReal
  else 0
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
  flow : ∀ s t, s < t → ∀ᵐ ω ∂P, H t ω = KPZChallenges.SHFPolymer.flow η d v ξ s t (H s ω) ω
  /-- `⟨H_0⟩ = 0`. -/
  normalised : ∀ᵐ ω ∂P, cellMean l (H 0 ω) = 0
end

/-! ### The size, the free energy and the displacement of the mollified equation -/
/-- The size of the fluctuations of the two-ended height, `A^l(r) = 1 + sd[𝔉^l_{0,r}(0,0)]`. -/
def twoEndedGrowthSize (η : Mollifier) (d v : ℝ) {l : ℝ≥0∞} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (ξ : NoiseSpace l → Ω → ℝ) (r : ℝ) : ℝ :=
  1 + Real.sqrt (variance (twoEndedHeight η d v ξ 0 r 0 0) P)

section
variable (η : Mollifier) (d v : ℝ) {Ω : Type*} [MeasurableSpace Ω]
/-- The mean `E[𝔉_{0,t}(0,0)]` of the two-ended height on the plane. -/
def meanHeight (P : Measure Ω) (ξ : NoiseSpace ⊤ → Ω → ℝ) (t : ℝ) : ℝ :=
  ∫ ω, twoEndedHeight η d v ξ 0 t 0 0 ω ∂P

/-- The free energy (velocity) `γ = lim_{t→∞} t⁻¹ E[𝔉_{0,t}(0,0)]` (real `t`; Mathlib's
`limUnder`). -/
def velocity (P : Measure Ω) (ξ : NoiseSpace ⊤ → Ω → ℝ) : ℝ :=
  limUnder atTop fun t : ℝ => meanHeight η d v P ξ t / t

/-- The height with its free value, `𝔉°_{s,t}(x,y) = 𝔉_{s,t}(x,y) + log p_{t-s}(y-x)`. -/
def freeHeight {l : ℝ≥0∞} (ξ : NoiseSpace l → Ω → ℝ) (s t : ℝ) (x y : Plane) (ω : Ω) : ℝ :=
  twoEndedHeight η d v ξ s t x y ω + Real.log (heatKernel (t - s) (y - x))
end

section
variable {Ω : Type*} [MeasurableSpace Ω]
/-- The distance `𝔯(t) = √(t A(t))` on the plane. -/
def growthRadius (η : Mollifier) (d v : ℝ) (P : Measure Ω) (ξ : NoiseSpace ⊤ → Ω → ℝ) (t : ℝ) :
    ℝ :=
  Real.sqrt (t * twoEndedGrowthSize η d v P ξ t)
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

/-- The cutoff `e^{-2π/v}` of the equation in units of `R_*` (Section 2), for which `R_* = 1`. -/
def refCutoff (v : ℝ) : ℝ := Real.exp (-(2 * π / v))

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

/-- The radius `𝔯(T) = (T · flowSize)^{1/2}` ((1.9)). -/
def flowRadius (P : Measure Ω) (Z : Flow Ω) (b T : ℝ) : ℝ :=
  Real.sqrt (T * flowSize P Z b T)

/-- The free energy `lim_{T→∞} E[G^{Z,b}_{0,T}(0,0)]/T` of a flow (Mathlib's `limUnder`: an
arbitrary number where the limit does not exist; its existence is part of Theorem D). -/
def flowFreeEnergy (P : Measure Ω) (Z : Flow Ω) (b : ℝ) : ℝ :=
  limUnder atTop fun T : ℝ => (∫ ω, flowGain Z b 0 T 0 0 ω ∂P) / T

/-- The number `γ₀` read from a flow `Z` of parameter `θ`:
`e^{-θ} lim_{T→∞} E[G^{Z,R_*(θ)²}_{0,T}(0,0)]/T` (Theorem D(a)). -/
def gammaZero (η : Mollifier) (θ : ℝ) (P : Measure Ω) (Z : Flow Ω) : ℝ :=
  Real.exp (-θ) * flowFreeEnergy P Z (unitLength η θ ^ 2)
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

/-! ### Path measures of the mollified equation -/
section
open scoped unitInterval
/-- The bridges as a Markov kernel from the endpoints `(x, y)` to paths:
`(x, y) ↦ P^{x,y}_{s,t}`. -/
def bridgeKernel (s t : ℝ) : Kernel (Plane × Plane) Path :=
  (Kernel.id ×ₖ Kernel.const (Plane × Plane) stdBridge).map
    fun p => bridgePath s t p.1.1 p.1.2 p.2
end

section
variable (η : Mollifier) (d v : ℝ) {l : ℝ≥0∞} {Ω : Type*} [MeasurableSpace Ω]
/-- The measure on paths before normalisation,
`𝐌^I(dX) = ∬ 𝒲_{I∩[s,t]}(X) P^{x,y}_{s,t}(dX) ω(dx,dy)`; its total mass is `mass`. -/
def pathMeasure (ξ : NoiseSpace l → Ω → ℝ) (I : Set ℝ) (s t : ℝ)
    (ν : Kernel Ω (Plane × Plane)) (ω : Ω) : Measure Path :=
  ((bridgeKernel s t ∘ₖ ν) ω).withDensity fun X =>
    ENNReal.ofReal (weight η d v ξ (I ∩ Set.Icc s t) X ω)

/-- The law of the path `𝐏^I = (mass)⁻¹ 𝐌^I` (Section 2; `0` where the mass is `0` or `∞`). -/
def pathLaw (ξ : NoiseSpace l → Ω → ℝ) (I : Set ℝ) (s t : ℝ)
    (ν : Kernel Ω (Plane × Plane)) (ω : Ω) : Measure Path :=
  (mass η d v ξ I s t ν ω)⁻¹ • pathMeasure η d v ξ I s t ν ω
end

/-! ### The polymers (Section 7, (1.17)) -/
section
variable {Ω : Type*} [MeasurableSpace Ω]
/-- Continuous paths on the interval `[a, c]`. -/
abbrev PathOn (a c : ℝ) := C(Set.Icc a c, Plane)

/-- Evaluate a path on `[a, c]` at the time `t` projected to `[a, c]`. -/
def evalPath {a c : ℝ} (h : a ≤ c) (X : PathOn a c) (t : ℝ) : Plane :=
  X (Set.projIcc a c h t)

/-- The paths that reach the distance `r` from the origin: `sup_t |X_t| ≥ r`. -/
def exitEvent {a c : ℝ} (r : ℝ) : Set (PathOn a c) := {X | ∃ s, r ≤ ‖X s‖}

/-- The paths that go beyond the distance `r` from the origin: `sup_t |X_t| > r`. -/
def strictExitEvent {a c : ℝ} (r : ℝ) : Set (PathOn a c) := {X | ∃ s, r < ‖X s‖}

/-- The product of the pieces `Z_{t_0,t_1}` and `Z_{t_i + ς, t_{i+1}}`, `1 ≤ i ≤ m`. -/
def gapPieces (Z : Flow Ω) (ς : ℝ) {m : ℕ} (t : Fin (m + 2) → ℝ) (ω : Ω) :
    Measure (Fin (m + 1) → Plane × Plane) :=
  Measure.pi fun i : Fin (m + 1) =>
    Z (if i = 0 then t 0 else t i.castSucc + ς) (t i.succ) ω

/-- The positions `x_0, …, x_{m+1}` read from the pairs `(x_0, x_1), (x'_2, x_2), …`. -/
def gapPositions {m : ℕ} (z : Fin (m + 1) → Plane × Plane) : Fin (m + 2) → Plane :=
  Fin.cons (z 0).1 fun i => (z i).2

/-- `N^ς(ψ) = ∫ p_b(x_0) ψ(x_0, …, x_{m+1}) p_b(x_{m+1}) ∏_i p_ς(x'_{i+1} - x_i)` against the
pieces: the flow at the times `t_0 < … < t_{m+1}`, joined through the free motion during the
time `ς` (Section 7.1). -/
def gapIntegral (Z : Flow Ω) (b ς : ℝ) {m : ℕ} (t : Fin (m + 2) → ℝ)
    (ψ : (Fin (m + 2) → Plane) → ℝ) (ω : Ω) : ℝ :=
  ∫ z, heatKernel b (gapPositions z 0) * ψ (gapPositions z) *
      heatKernel b (gapPositions z (Fin.last (m + 1))) *
      ∏ i : Fin m, heatKernel ς ((z i.succ).1 - (z i.castSucc).2) ∂(gapPieces Z ς t ω)

/-- `Pol` is the polymer `𝐏^{Z,b}_T` of the flow `Z` (1.17): a measurable random probability
measure on `C([b, T-b], ℝ²)` whose finite-dimensional integrals are the limits in probability of
`N^ς(ψ)/N^ς(1)` as `ς ↓ 0`, for every bounded continuous `ψ`. -/
def IsPolymerOf (P : Measure Ω) (Z : Flow Ω) (b T : ℝ) (h : b ≤ T - b)
    (Pol : Ω → ProbabilityMeasure (PathOn b (T - b))) : Prop :=
  Measurable Pol ∧
  ∀ (m : ℕ) (t : Fin (m + 2) → ℝ), StrictMono t → t 0 = b → t (Fin.last (m + 1)) = T - b →
    ∀ ψ : (Fin (m + 2) → Plane) →ᵇ ℝ,
      TendstoInMeasure P
        (fun ς ω => gapIntegral Z b ς t ψ ω / gapIntegral Z b ς t (fun _ => 1) ω) (𝓝[>] 0)
        (fun ω => ∫ X, ψ (fun i => evalPath h X (t i)) ∂(Pol ω : Measure (PathOn b (T - b))))

/-- A measure as a probability measure: itself if it is one, else the Dirac mass at `x₀`. -/
def toProb {X : Type*} [MeasurableSpace X] (x₀ : X) (μ : Measure X) : ProbabilityMeasure X :=
  open Classical in
  if h : IsProbabilityMeasure μ then ⟨μ, h⟩ else ⟨Measure.dirac x₀, inferInstance⟩

/-- The polymer `𝐏^v_T` of the mollified equation in units of `R_*`: the law, given the noise, of
the bridge from `(0,0)` to `(T,0)` reweighted by the noise during `[1, T-1]`, restricted to
`[1, T-1]` (the Dirac mass at the zero path where this is not a probability measure). -/
def mollifiedPolymer (η : Mollifier) (v : ℝ) (ξ : NoiseSpace ⊤ → Ω → ℝ) (T : ℝ) (ω : Ω) :
    ProbabilityMeasure (PathOn 1 (T - 1)) :=
  toProb (ContinuousMap.const _ 0)
    ((pathLaw η (refCutoff v) v ξ (Set.Icc 1 (T - 1)) 0 T
      (ProbabilityTheory.Kernel.const Ω (Measure.dirac ((0 : Plane), (0 : Plane)))) ω).map
      fun X : Path => X.restrict (Set.Icc 1 (T - 1)))
end

/-! ### Strong limits (the companion paper, Section 8 and Theorem 8.1) -/
/-- The time pairs `s < t` of the first field. -/
abbrev OrderedTimes := {st : ℝ × ℝ // st.1 < st.2}

/-- A spatial slice of the two-ended field, with the compact-open topology. -/
abbrev KernelSlice := C(Plane × Plane, ℝ)

/-- The two-ended field on its open time domain, with the compact-open topology. -/
abbrev Landscape := C(OrderedTimes × (Plane × Plane), ℝ)

/-- The height field with the compact-open topology. -/
abbrev LimitHeight := C(ℝ × Plane, ℝ)

/-- Evaluation of `𝓛_{s,t}(x,y)`. -/
def landscapeValue (L : Landscape) (s t : ℝ) (hst : s < t) (x y : Plane) : ℝ :=
  L (⟨(s, t), hst⟩, (x, y))

/-- Restrict `𝓛` to an ordered time pair. -/
def kernelSlice (L : Landscape) (st : OrderedTimes) : KernelSlice :=
  L.comp ⟨fun z => (st, z), by fun_prop⟩

/-- Restrict `h` to time `t`. -/
def limitHeightSlice (h : LimitHeight) (t : ℝ) : C(Plane, ℝ) :=
  h.comp ⟨fun x => (t, x), by fun_prop⟩
/-! ### The range of the cutoff and the noise strength -/
/-- The window (e.window) of Section 2.1 of the companion paper, with the constant `C₀` (`V'` there), for the cutoff
`d` and the strength `v`: `0 < d ≤ 1`, `0 < v ≤ C₀` and `|1/v - (2π)⁻¹ log(1/d)| ≤ C₀`. -/
structure TwoSidedWindow (C₀ d v : ℝ) : Prop where
  /-- `d > 0`. -/
  d_pos : 0 < d
  /-- `d ≤ 1`. -/
  d_le_one : d ≤ 1
  /-- `v > 0`. -/
  v_pos : 0 < v
  /-- `v ≤ C₀`. -/
  v_le : v ≤ C₀
  /-- `|1/v - (2π)⁻¹ log(1/d)| ≤ C₀`. -/
  abs_sub_le : |1 / v - (2 * Real.pi)⁻¹ * Real.log (1 / d)| ≤ C₀

/-! ### The rescaled two-ended field -/
section
/-- One equation in a sequence of Section 1.4 of the companion paper (cutoff, strength, torus side and time `T`).
Planar and torus noises can live on different spaces. The planar law gives `A` and `γ`, the torus law gives the field.
`Cw` is the constant of the window (e.window) that contains the parameters. -/
structure KernelScale (Cw : ℝ) where
  /-- Planar probability space. -/
  Ωp : Type
  /-- Planar measurable structure. -/
  mp : MeasurableSpace Ωp
  /-- Planar probability measure. -/
  Pp : @Measure Ωp mp
  /-- Normalisation of the planar measure. -/
  probPp : IsProbabilityMeasure Pp
  /-- Planar noise. -/
  ξp : NoiseSpace ⊤ → Ωp → ℝ
  /-- Regular planar white noise. -/
  whiteP : @IsRegularWhiteNoise ⊤ Ωp mp ξp Pp
  /-- Finite torus side `L`. -/
  side : ℝ≥0∞
  /-- `L ≥ 8` (Section 2.1 of the companion paper). -/
  side_ge : 8 ≤ side
  /-- The side is finite. -/
  side_lt : side < ⊤
  /-- Torus probability space. -/
  Ω : Type
  /-- Torus measurable structure. -/
  m : MeasurableSpace Ω
  /-- Torus probability measure. -/
  P : @Measure Ω m
  /-- Normalisation of the torus measure. -/
  probP : IsProbabilityMeasure P
  /-- Torus noise. -/
  ξ : NoiseSpace side → Ω → ℝ
  /-- Regular torus white noise. -/
  white : @IsRegularWhiteNoise side Ω m ξ P
  /-- Cutoff in the same units. -/
  d : ℝ
  /-- Noise strength. -/
  v : ℝ
  /-- The enclosing window. -/
  window : TwoSidedWindow Cw d v
  /-- Duration of one unit of scaled time. -/
  T : ℝ

attribute [instance] KernelScale.mp KernelScale.m KernelScale.probPp KernelScale.probP
variable {Cw : ℝ}
/-- The planar fluctuation size for the equation of this scale. -/
def KernelScale.size (S : KernelScale Cw) (η : Mollifier) (t : ℝ) : ℝ :=
  twoEndedGrowthSize η S.d S.v S.Pp S.ξp t

/-- The planar distance scale. -/
def KernelScale.radius (S : KernelScale Cw) (η : Mollifier) : ℝ :=
  growthRadius η S.d S.v S.Pp S.ξp S.T

/-- The scaling condition. Finite prefix restrictions do not affect
either limit. -/
def IsJointScaling (η : Mollifier) (S : ℕ → KernelScale Cw) : Prop :=
  Tendsto (fun n => (S n).T) atTop atTop ∧
  Tendsto (fun n => (S n).side.toReal / (S n).radius η) atTop atTop

/-- The prelimit `𝓛^T_{s,t}` of (e.rescaled) of the companion paper, with `H_{s,t}` the height of the torus.
It represents the specified kernel when `T(t-s) ≥ 2`. -/
def KernelScale.landscape (S : KernelScale Cw) (η : Mollifier) (s t : ℝ) (x y : Plane)
    (ω : S.Ω) : ℝ :=
  (freeHeight η S.d S.v S.ξ (S.T * s) (S.T * t) (S.radius η • x) (S.radius η • y) ω -
      velocity η S.d S.v S.Pp S.ξp * (S.T * (t - s))) / S.size η S.T
end

/-! ### Strong limits -/
section
variable {η : Mollifier} {Cw : ℝ}
/-- The prelimit data for one equation of the sequence, with the two-sided stationary solution
as part of the data. -/
structure StationaryScale (η : Mollifier) (Cw : ℝ) extends KernelScale Cw where
  /-- The stationary solution before anchoring and scaling. -/
  H : ℝ → Ω → Height
  /-- The standing hypothesis of stationarity modulo constants. -/
  stationary : IsStationarySolution η d v ξ P H
  /-- The stationary law of the normalized torus height, supplied explicitly. -/
  μ : Measure Height
  /-- This law satisfies the stationary-law characterization. -/
  stationaryMeasure : IsStationaryLaw η d v side μ
  /-- The centered stationary height has this law at every time. -/
  heightLaw : ∀ t, P.map (fun ω => center side (H t ω)) = μ

/-- Turn the spatial slice of `𝓛^T` into an element of the compact-open space.
The continuity branch always applies on `T(t-s) ≥ 2`: the two-ended height is convex up to a quadratic term. In a
fixed finite list the time-duration guard holds eventually. -/
def KernelScale.continuousSlice (S : KernelScale Cw) (η : Mollifier) (st : OrderedTimes)
    (ω : S.Ω) : KernelSlice :=
  open Classical in
  if 2 ≤ S.T * (st.1.2 - st.1.1) then
    let f := fun z : Plane × Plane => S.landscape η st.1.1 st.1.2 z.1 z.2 ω
    if hf : Continuous f then ⟨f, hf⟩ else 0
  else 0

/-- The spatial slice `h^T_t`.
The continuous branch applies almost surely by periodicity and heat smoothing. -/
def StationaryScale.heightSlice (S : StationaryScale η Cw) (t : ℝ)
    (ω : S.toKernelScale.Ω) : Height :=
  toHeight fun x =>
    (smoothedHeight 1 (S.H (S.T * t) ω) (S.toKernelScale.radius η • x) -
      smoothedHeight 1 (S.H 0 ω) 0 -
        velocity η S.d S.v S.Pp S.ξp * (S.T * t)) / S.toKernelScale.size η S.T

/-- Convergence jointly at finite lists of time pairs and single times, locally uniformly in
space. The two lists have independent lengths.
The law of a prelimit coordinate is the law on that equation's own probability space. -/
def StrongLimitAlong {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Ω → Landscape × LimitHeight) (S : ℕ → StationaryScale η Cw) : Prop :=
  IsJointScaling η (fun n => (S n).toKernelScale) ∧ Measurable Z ∧
  ∀ (k m : ℕ) (times : Fin k → OrderedTimes) (heightTimes : Fin m → ℝ),
    TendstoInDistribution
      (fun n (ω : (S n).toKernelScale.Ω) =>
        ((fun i => (S n).toKernelScale.continuousSlice η (times i) ω),
          fun j => (S n).heightSlice (heightTimes j) ω)) atTop
      (fun ω => ((fun i => kernelSlice (Z ω).1 (times i)),
        fun j => limitHeightSlice (Z ω).2 (heightTimes j)))
      (fun n => (S n).toKernelScale.P) P
end

/-- A strong limit: a measurable pair of continuous fields that is the joint limit in law of the
rescaled kernels and stationary heights along some sequence of equations. -/
def IsStrongLimit (η : Mollifier) (Cw : ℝ) {Ω : Type}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Ω → Landscape × LimitHeight) : Prop :=
  ∃ S : ℕ → StationaryScale η Cw, StrongLimitAlong P Z S

/-- The size `q(r) = sd[𝓛_{0,r}(0,0)]` of a strong limit. -/
def limitSize {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (L : Ω → Landscape)
    (r : ℝ) (hr : 0 < r) : ℝ :=
  Real.sqrt (variance (fun ω => landscapeValue (L ω) 0 r hr 0 0) P)

/-! ### The rescaled logarithm of the flow (1.18) -/
section
variable {Ω : Type*} [MeasurableSpace Ω]
/-- A real function on `ℝ² × ℝ²` as an element of `KernelSlice`, or `0` if it is not
continuous. -/
def sliceOf (f : Plane × Plane → ℝ) : KernelSlice :=
  open Classical in
  if hf : Continuous f then ⟨f, hf⟩ else 0

/-- `𝓛^{Z,T}_{s,t}(x,y) = (log K^{Z,1}_{Ts,Tt}(𝔯x, 𝔯y) - γ T (t-s))/A` with
`γ = flowFreeEnergy P Z 1`, `A = A(T)`, `𝔯 = 𝔯(T)` (smoothing time `1`); `0` if `T(t-s) ≤ 2`. For
a limit point in units of `R_*` it is `𝓛^{*,T}` of (1.18). -/
def flowLandscape (P : Measure Ω) (Z : Flow Ω) (T : ℝ) (st : OrderedTimes) (ω : Ω) :
    KernelSlice :=
  open Classical in
  if 2 < T * (st.1.2 - st.1.1) then
    sliceOf fun z => (Real.log (flowKernel Z 1 (T * st.1.1) (T * st.1.2)
        (flowRadius P Z 1 T • z.1) (flowRadius P Z 1 T • z.2) ω).toReal -
      flowFreeEnergy P Z 1 * T * (st.1.2 - st.1.1)) / flowSize P Z 1 T
  else 0

/-- `𝓛^θ_{s,t}(x,y) = (log K^{θ,R_*²}_{s,t}(A^{1/2}x, A^{1/2}y) - γ₀ e^θ (t-s))/A` of
Theorem F(a), `A = A_θ(1)`, for a flow `Z` of parameter `θ`; `0` if `t - s ≤ 2R_*(θ)²`. -/
def flowLandscapeAt (η : Mollifier) (θ : ℝ) (P : Measure Ω) (Z : Flow Ω) (st : OrderedTimes)
    (ω : Ω) : KernelSlice :=
  open Classical in
  let b := unitLength η θ ^ 2
  let A := flowSize P Z b 1
  if 2 * b < st.1.2 - st.1.1 then
    sliceOf fun z => (Real.log (flowKernel Z b st.1.1 st.1.2
        (Real.sqrt A • z.1) (Real.sqrt A • z.2) ω).toReal -
      gammaZero η θ P Z * Real.exp θ * (st.1.2 - st.1.1)) / A
  else 0
end

/-! ### Theorem E -/
/-- **Theorem E(a) (Limit of the polymers of the mollified equation).** Let `T > 2`. Along
strengths `v_k → 0` along which the kernels in units of `R_*` converge to `Z₀`, the pair
`(𝐏^{v_k}_T, K^1_{0,T}(0,0))` converges in law to `(𝐏_T, K^{Z₀,1}_{0,T}(0,0))`, for the Borel
σ-algebra of the weak topology on the probability measures on `C([1, T-1], ℝ²)`. (The paper: as
`v → 0`, for SHF(θ_*).) -/
def TheoremE.partLimit.Stmt : Prop :=
  ∀ (η : Mollifier) (v : ℕ → ℝ), (∀ k, 0 < v k) → Tendsto v atTop (𝓝 0) →
  ∀ (N : NoiseSequence) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z₀ : Flow Ω), IsRefLimitPoint η P Z₀ →
    FlowTendsto N.P (fun k => kernelFlow η (refCutoff (v k)) (v k) (N.ξ k)) P Z₀ →
  ∀ (T : ℝ) (h : (1 : ℝ) ≤ T - 1), 2 < T →
  ∀ Pol : Ω → ProbabilityMeasure (PathOn 1 (T - 1)), IsPolymerOf P Z₀ 1 T h Pol →
    letI : MeasurableSpace (ProbabilityMeasure (PathOn 1 (T - 1)) × ℝ) := borel _
    haveI : BorelSpace (ProbabilityMeasure (PathOn 1 (T - 1)) × ℝ) := ⟨rfl⟩
    TendstoInDistribution
      (fun k ω => (mollifiedPolymer η (v k) (N.ξ k) T ω,
        heatKernel T 0 * (twoEndedMass η (refCutoff (v k)) (v k) (N.ξ k) 0 T 0 0 ω).toReal))
      atTop (fun ω => (Pol ω, (flowKernel Z₀ 1 0 T 0 0 ω).toReal)) N.P P

/-- **Theorem E(b)-(d) (Localisation, exit, every parameter).** There are `C, c > 0` and `T₀`,
depending only on `η`, such that for every θ-limit point `Z` (`R_* = R_*(θ)`) and `T > 2R_*²`,
every polymer `𝐏 = 𝐏^{θ,R_*²}_T` of `Z` satisfies
(b) `𝐏̄[sup |X_t| > z 𝔯_θ(T)] ≤ C e^{-cz²}` for `z ≥ 0`, and, if `T ≥ T₀ R_*²`,
(c) `𝐏̄[sup |X_t| ≥ c 𝔯_θ(T)] ≥ c`, and with probability at least `c/2` the polymer gives a mass
of at least `c/2` to the paths that leave the disk of radius `c 𝔯_θ(T)`; here `𝐏̄ = E[𝐏]`. -/
def TheoremE.Stmt : Prop :=
  ∀ η : Mollifier, ∃ C c T₀ : ℝ, 0 < C ∧ 0 < c ∧
  ∀ (θ : ℝ) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Flow Ω), IsLimitPoint η θ P Z →
  ∀ (T : ℝ) (h : unitLength η θ ^ 2 ≤ T - unitLength η θ ^ 2), 2 * unitLength η θ ^ 2 < T →
  ∀ Pol : Ω → ProbabilityMeasure (PathOn (unitLength η θ ^ 2) (T - unitLength η θ ^ 2)),
    IsPolymerOf P Z (unitLength η θ ^ 2) T h Pol →
    let r := flowRadius P Z (unitLength η θ ^ 2) T
    (∀ z : ℝ, 0 ≤ z →
      ∫⁻ ω, (Pol ω).toMeasure (strictExitEvent (z * r)) ∂P ≤
        ENNReal.ofReal (C * Real.exp (-c * z ^ 2))) ∧
    (T₀ * unitLength η θ ^ 2 ≤ T →
      ENNReal.ofReal c ≤ ∫⁻ ω, (Pol ω).toMeasure (exitEvent (c * r)) ∂P ∧
      ENNReal.ofReal (c / 2) ≤
        P {ω | ENNReal.ofReal (c / 2) ≤ (Pol ω).toMeasure (exitEvent (c * r))})

/-! ### Theorem F -/
/-- **Theorem F (Limits of the flow at large times are strong limits).** For every limit point
`Z₀` in units of `R_*` and every `T_k → ∞` there are a subsequence `φ` and a strong limit
`(𝓛, h)` (window constant `1`) such that
(a) for every finite list of `s_i < t_i`, `(𝓛^{*,T_{φ k}}_{s_i,t_i})_i → (𝓛_{s_i,t_i})_i` in law,
locally uniformly on `ℝ² × ℝ²`, and the same for `𝓛^{θ_{φ k}}` with `θ_k = θ_* + log T_k` (for
the dilations of `Z₀`);
(b) `A_*(t T_{φ k})/A_*(T_{φ k}) → Var[𝓛_{0,t}(0,0)]^{1/2}` for every `t > 0`. -/
def TheoremF.Stmt : Prop :=
  ∀ (η : Mollifier) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z₀ : Flow Ω), IsRefLimitPoint η P Z₀ →
  ∀ T : ℕ → ℝ, Tendsto T atTop atTop →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (_ : IsProbabilityMeasure P')
      (W : Ω' → Landscape × LimitHeight), IsStrongLimit η 1 P' W ∧
      (∀ (n : ℕ) (st : Fin n → OrderedTimes),
        TendstoInDistribution (fun k ω i => flowLandscape P Z₀ (T (φ k)) (st i) ω) atTop
          (fun ω i => kernelSlice (W ω).1 (st i)) (fun _ => P) P' ∧
        TendstoInDistribution
          (fun k ω i => flowLandscapeAt η (thetaStar η + Real.log (T (φ k))) P
            (dilate (unitLength η (thetaStar η + Real.log (T (φ k)))) Z₀) (st i) ω) atTop
          (fun ω i => kernelSlice (W ω).1 (st i)) (fun _ => P) P') ∧
      ∀ (t : ℝ) (ht : 0 < t),
        Tendsto (fun k => flowSize P Z₀ 1 (t * T (φ k)) / flowSize P Z₀ 1 (T (φ k))) atTop
          (𝓝 (limitSize P' (fun ω => (W ω).1) t ht))

/-- **Theorem E(a).** -/
theorem theoremE_partLimit : TheoremE.partLimit.Stmt := by
  sorry

/-- **Theorem E(b)-(d).** -/
theorem theoremE : TheoremE.Stmt := by
  sorry

/-- **Theorem F.** -/
theorem theoremF : TheoremF.Stmt := by
  sorry

end KPZChallenges.SHFPolymer
