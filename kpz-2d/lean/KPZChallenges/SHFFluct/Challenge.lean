module

public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Theorems C and D of the stochastic heat flow paper, stated from Mathlib alone

Armstrong and Loher, *Weak and strong coupling for the critical two-dimensional stochastic heat
flow*: Theorem C (fluctuations of the flow), Theorem D (free energy of the flow), and the forms of
Theorems C(a) and D that rest on Tsai's uniqueness, with Tsai's facts as a hypothesis. Theorems A
and B are the challenge `SHF`, Theorems E and F the challenge `SHFPolymer`.

The file defines the plane, white noise, the Feynman–Kac kernels of the mollified stochastic heat
equation (1.2) and its free energy, the critical window `R_* = ε e^{2π/v}` (Section 1.1), random
flows of measures on `ℝ² × ℝ²` and their convergence in law, the limit points of the kernels (the
flow `Z^θ`, see below), and the smoothed kernels, gains and sizes (1.8), (1.9). The statements
are `TheoremC.Stmt`, `Tsai.sizeFunction.Stmt`, `TheoremD.Stmt`, `TheoremD.partExchange.Stmt`,
`Tsai.exchange.Stmt` and `Tsai.mollifierIndependence.Stmt`; the six theorems at the end of the file
assert them. The definitions are copies of those of the library `KPZ`, which proves the theorems:
see `Solution.lean`. References such as Section 2 and (1.8) are to sections and equations of the
paper.

*The flow.* The paper names the flow SHF(θ) of Tsai and uses its uniqueness. Here the flow is
any limit point: a random flow `Z` that is the limit in law of the kernels `𝒵_{s,t}(x,y) dx dy`
of the mollified equation, in units of `R_*`, along some strengths `v_k → 0` (`IsRefLimitPoint`),
read in the unit `R_*(θ)` (`IsLimitPoint`). Every statement holds for every limit point, with the
same constants. Convergence in law of random measures is convergence of the finite-dimensional
laws of their pairings with compactly supported continuous test functions. The statements that
need Tsai's uniqueness take `TsaiFacts θ` (all θ-limit points have one law) as a hypothesis.
-/

@[expose] public noncomputable section

namespace KPZChallenges.SHFFluct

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

/-- Two families indexed by `J` have the same finite-dimensional laws. -/
def SameFddLaw {J E : Type*} [MeasurableSpace E] {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] (P₁ : Measure Ω₁) (X₁ : J → Ω₁ → E) (P₂ : Measure Ω₂)
    (X₂ : J → Ω₂ → E) : Prop :=
  ∀ (n : ℕ) (j : Fin n → J),
    P₁.map (fun ω (i : Fin n) => X₁ (j i) ω) = P₂.map (fun ω (i : Fin n) => X₂ (j i) ω)


/-! ### The free energy of the mollified equation and the mass of a disk -/
section
variable (η : Mollifier) (d v : ℝ) {Ω : Type*} [MeasurableSpace Ω]
/-- The mean `E[𝔉_{0,t}(0,0)]` of the two-ended height on the plane; for `d = e^{-2π/v}` it is
`E[G_t]` of (1.14). -/
def meanHeight (P : Measure Ω) (ξ : NoiseSpace ⊤ → Ω → ℝ) (t : ℝ) : ℝ :=
  ∫ ω, twoEndedHeight η d v ξ 0 t 0 0 ω ∂P

/-- The free energy `γ = lim_{t→∞} t⁻¹ E[𝔉_{0,t}(0,0)]` (real `t`; Mathlib's `limUnder`); for
`d = e^{-2π/v}` it is `γ(v)` of (1.14). -/
def velocity (P : Measure Ω) (ξ : NoiseSpace ⊤ → Ω → ℝ) : ℝ :=
  limUnder atTop fun t : ℝ => meanHeight η d v P ξ t / t
end

/-- The uniform density `𝒰_q = (πq²)⁻¹ 1_{B_q}` on the closed disk of radius `q`. -/
def uniformDisk (q : ℝ) (x : Plane) : ℝ :=
  (Real.pi * q ^ 2)⁻¹ * (Metric.closedBall (0 : Plane) q).indicator (fun _ => (1 : ℝ)) x

/-- `log Z_{0,T}(𝒰_q ⊗ 1) = log ∬ 𝒰_q(x) Z_{0,T}(dx, dy)`. -/
def diskLog {Ω : Type*} [MeasurableSpace Ω] (Z : Flow Ω) (T q : ℝ) (ω : Ω) : ℝ :=
  Real.log (∫⁻ z, ENNReal.ofReal (uniformDisk q z.1) ∂(Z 0 T ω)).toReal

/-! ### Theorem C -/
/-- **Theorem C (Fluctuations of the flow).** There is `δ ∈ (0, 1/4)` (and constants depending on
`η`; absolute constants `C₁, c₁` in the tails of (b), chosen before `η`) such that for every `θ`
and every θ-limit point `Z`, with `R_* = R_*(θ)`, `A = A_θ`, `𝔯 = 𝔯_θ`, `γ₀ = gammaZero η θ P Z`:
(a) `C⁻¹(T/S)^δ ≤ A(T)/A(S) ≤ C(T/S)^{1/2-δ}` for `T ≥ S ≥ R_*²`; and, for the dilations
`dilate (R_*(θ)) Z₀` of one limit point `Z₀` in units of `R_*`,
`C⁻¹e^{δ(θ-θ')} ≤ A_θ(1)/A_{θ'}(1) ≤ Ce^{(1/2-δ)(θ-θ')}` for `θ ≥ θ' ≥ θ_*`;
(b) for `G = G^{θ,b}_{0,T}(x,y)`, `T > 2b`: `E[exp(c₁|G - E G|/(1 + Var[G]^{1/2}))] ≤ C₁`,
`P[G ∈ [a, a']] ≤ C₁(1 + a' - a)/(1 + Var[G]^{1/2})`, `z ↦ log P[G + E ≥ z]` is concave for an
independent exponential `E` of mean one (the second coordinate under `P ⊗ Exp(1)`); and for
`T > 2R_*²`, `|G^{θ,R_*²}_{0,T}(𝔯x, 𝔯y) - γ₀ e^θ T| ≤ M (1 + |x| + |y|)^α` with
`‖M‖_p ≤ C(p, α) A(T)`;
(c) `‖G^{θ,b}_{0,T}(0,0) - G_θ(T)‖_p ≤ C(p)(1 + log₊(R_*²/b) + (b/R_*²) 1_{b > R_*²})` for
`T > 2 max(b, R_*²)`;
(d) for `0 < b < 1/2` and `θ ≥ θ₀(b)`:
`C(b)⁻¹A(1) ≤ 1 + Var[G^{θ,b}_{0,1}(0,0)]^{1/2} ≤ C(b)A(1)` and
`‖G^{θ,b}_{0,1}(0,0) - γ₀(1-2b)e^θ‖_p ≤ C(p,b) A(1)`;
(e) for `d > 0`, `D = log Z_{0,1}(B_d × ℝ²)` has the law of `log Z_{0,1}(ℝ² × B_d)`, and for
`θ ≥ θ₀(d)`: `‖D - γ₀e^θ‖_p ≤ C(p,d)A(1)`, `C(d)⁻¹A(1) ≤ 1 + Var[D]^{1/2} ≤ C(d)A(1)`,
`P[D ≤ γ₀e^θ - xA(1)] ≤ C(d)e^{-x²/C(d)}` (`x ≥ 0`) and
`P[D ≥ γ₀e^θ + xA(1)] ≥ ce^{-Cx²}` (`0 ≤ x ≤ cA(1)`).
"`A_θ(1)` is a function of `θ`" is `Tsai.sizeFunction.Stmt`. -/
def TheoremC.Stmt : Prop :=
  ∃ C₁ c₁ : ℝ, 0 < C₁ ∧ 0 < c₁ ∧
  ∀ η : Mollifier, ∃ δ C c : ℝ, 0 < δ ∧ δ < 1 / 4 ∧ 0 < C ∧ 0 < c ∧
  ∃ (Cp : ℝ → ℝ) (Cpα : ℝ → ℝ → ℝ), (∀ p, 0 < Cp p) ∧ (∀ p α, 0 < Cpα p α) ∧
  -- (a), second sentence: one scaling class
  (∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Z₀ : Flow Ω),
    IsRefLimitPoint η P Z₀ → ∀ θ θ' : ℝ, thetaStar η ≤ θ' → θ' ≤ θ →
      let A1 : ℝ → ℝ := fun θ => flowSize P (dilate (unitLength η θ) Z₀) (unitLength η θ ^ 2) 1
      C⁻¹ * Real.exp (δ * (θ - θ')) ≤ A1 θ / A1 θ' ∧
        A1 θ / A1 θ' ≤ C * Real.exp ((1 / 2 - δ) * (θ - θ'))) ∧
  -- (d), (e): thresholds uniform over limit points
  (∀ b : ℝ, 0 < b → b < 1 / 2 → ∃ θ₀ Cb : ℝ, 0 < Cb ∧ ∃ Cpb : ℝ → ℝ, (∀ p, 0 < Cpb p) ∧
    ∀ (θ : ℝ) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (Z : Flow Ω), IsLimitPoint η θ P Z → θ₀ ≤ θ →
      let A := flowSize P Z (unitLength η θ ^ 2) 1
      let G := flowGain Z b 0 1 0 0
      Cb⁻¹ * A ≤ 1 + Real.sqrt (variance G P) ∧ 1 + Real.sqrt (variance G P) ≤ Cb * A ∧
      ∀ p : ℝ, 1 ≤ p →
        eLpNorm (fun ω => G ω - gammaZero η θ P Z * (1 - 2 * b) * Real.exp θ)
          (ENNReal.ofReal p) P ≤ ENNReal.ofReal (Cpb p * A)) ∧
  (∀ d : ℝ, 0 < d → ∃ θ₀ Cd : ℝ, 0 < Cd ∧ ∃ Cpd : ℝ → ℝ, (∀ p, 0 < Cpd p) ∧
    ∀ (θ : ℝ) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (Z : Flow Ω), IsLimitPoint η θ P Z →
      let D : Ω → ℝ := fun ω =>
        Real.log (Z 0 1 ω (Metric.closedBall (0 : Plane) d ×ˢ Set.univ)).toReal
      let γ := gammaZero η θ P Z * Real.exp θ
      let A := flowSize P Z (unitLength η θ ^ 2) 1
      P.map D = P.map (fun ω =>
        Real.log (Z 0 1 ω (Set.univ ×ˢ Metric.closedBall (0 : Plane) d)).toReal) ∧
      (θ₀ ≤ θ →
        (∀ p : ℝ, 1 ≤ p →
          eLpNorm (fun ω => D ω - γ) (ENNReal.ofReal p) P ≤ ENNReal.ofReal (Cpd p * A)) ∧
        Cd⁻¹ * A ≤ 1 + Real.sqrt (variance D P) ∧ 1 + Real.sqrt (variance D P) ≤ Cd * A ∧
        (∀ x : ℝ, 0 ≤ x → P {ω | D ω ≤ γ - x * A} ≤
          ENNReal.ofReal (Cd * Real.exp (-x ^ 2 / Cd))) ∧
        (∀ x : ℝ, 0 ≤ x → x ≤ c * A → ENNReal.ofReal (c * Real.exp (-C * x ^ 2)) ≤
          P {ω | γ + x * A ≤ D ω}))) ∧
  ∀ (θ : ℝ) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Flow Ω), IsLimitPoint η θ P Z →
    let R2 := unitLength η θ ^ 2
    let A := flowSize P Z R2
    -- (a), first sentence
    (∀ S T : ℝ, R2 ≤ S → S ≤ T →
      C⁻¹ * (T / S) ^ δ ≤ A T / A S ∧ A T / A S ≤ C * (T / S) ^ (1 / 2 - δ)) ∧
    -- (b), tails with absolute constants
    (∀ (b T : ℝ) (x y : Plane), 0 < b → 2 * b < T →
      let G := flowGain Z b 0 T x y
      let sd := 1 + Real.sqrt (variance G P)
      (∫⁻ ω, ENNReal.ofReal (Real.exp (c₁ * |G ω - ∫ ω', G ω' ∂P| / sd)) ∂P) ≤
        ENNReal.ofReal C₁ ∧
      (∀ a a' : ℝ, P {ω | G ω ∈ Set.Icc a a'} ≤ ENNReal.ofReal (C₁ * (1 + (a' - a)) / sd)) ∧
      ConcaveOn ℝ Set.univ
        (fun z => Real.log ((P.prod (expMeasure 1)) {q | z ≤ G q.1 + q.2}).toReal)) ∧
    -- (b), the supremum
    (∀ T α p : ℝ, 2 * R2 < T → 0 < α → 1 ≤ p →
      ∃ M : Ω → ℝ,
        (∀ᵐ ω ∂P, ∀ x y : Plane,
          |flowGain Z R2 0 T (flowRadius P Z R2 T • x) (flowRadius P Z R2 T • y) ω -
            gammaZero η θ P Z * Real.exp θ * T| ≤ M ω * (1 + ‖x‖ + ‖y‖) ^ α) ∧
        eLpNorm M (ENNReal.ofReal p) P ≤ ENNReal.ofReal (Cpα p α * A T)) ∧
    -- (c)
    (∀ b T p : ℝ, 0 < b → 2 * max b R2 < T → 1 ≤ p →
      eLpNorm (fun ω => flowGain Z b 0 T 0 0 ω - flowGain Z R2 0 T 0 0 ω) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (Cp p * (1 + max (Real.log (R2 / b)) 0 + if R2 < b then b / R2 else 0)))

/-! ### Tsai's facts -/
/-- **Tsai's facts at the parameter `θ`**, an explicit hypothesis: any two θ-limit points, for
any two mollifiers, have the same finite-dimensional law (Tsai's uniqueness and convergence,
with his scaling for `θ ≠ θ_*`). -/
def TsaiFacts (θ : ℝ) : Prop :=
  ∀ (η₁ η₂ : Mollifier) (Ω₁ Ω₂ : Type) [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (P₁ : Measure Ω₁) (P₂ : Measure Ω₂) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (Z₁ : Flow Ω₁) (Z₂ : Flow Ω₂),
    IsLimitPoint η₁ θ P₁ Z₁ → IsLimitPoint η₂ θ P₂ Z₂ →
    SameFddLaw P₁ (flowPairings Z₁) P₂ (flowPairings Z₂)

/-- **Theorem C(a), second sentence, from Tsai's facts**: "`A_θ(1)` is a function of `θ`". For
one mollifier, the size `A_θ(T)` is the same for all θ-limit points. -/
def Tsai.sizeFunction.Stmt : Prop :=
  ∀ (η : Mollifier) (θ : ℝ), TsaiFacts θ →
  ∀ (Ω₁ Ω₂ : Type) [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (P₁ : Measure Ω₁) (P₂ : Measure Ω₂) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (Z₁ : Flow Ω₁) (Z₂ : Flow Ω₂),
    IsLimitPoint η θ P₁ Z₁ → IsLimitPoint η θ P₂ Z₂ →
    ∀ T : ℝ, flowSize P₁ Z₁ (unitLength η θ ^ 2) T = flowSize P₂ Z₂ (unitLength η θ ^ 2) T

/-! ### Theorem D -/
/-- **Theorem D (Free energy of the flow)**, (a)-(d) and "well defined and negative", with
constants depending only on `η`, for every limit point `Z₀` in units of `R_*` and its dilations
`Z = dilate (R_*(θ)) Z₀` (the flow of parameter `θ`): `γ₀ = gammaZero η θ_* P Z₀` is negative and
is also the number read from `Z` at every `θ`; (a) `G^{θ,b}_{0,T}(0,0)/T → γ₀e^θ` in every `L^p`;
(b) `-C ≤ γ₀e^θT - E[G_θ(T)] ≤ C min(A_θ(T), (T/R_*²)^{3/5})` and
`‖G_θ(T) - γ₀e^θT‖_p ≤ C(p)A_θ(T)` for `T > 2R_*²`; (c)
`P[G_θ(T) ≥ γ₀e^θT + zA_θ(T)] ≥ e^{-C(1+z)²}` for `T ≥ T₀R_*²`, `z ≥ 0`; (d)
`t⁻¹ log Z_{0,t}(𝒰_{d√t} ⊗ 1) → γ₀e^θ` in every `L^p`. "It does not depend on the mollifier"
and (1.15) are `Tsai.mollifierIndependence.Stmt`, `Tsai.exchange.Stmt` and
`TheoremD.partExchange.Stmt`. -/
def TheoremD.Stmt : Prop :=
  ∀ η : Mollifier, ∃ C T₀ : ℝ, 0 < C ∧ ∃ Cp : ℝ → ℝ, (∀ p, 0 < Cp p) ∧
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Z₀ : Flow Ω),
    IsRefLimitPoint η P Z₀ →
    let γ₀ := gammaZero η (thetaStar η) P Z₀
    γ₀ < 0 ∧
    ∀ θ : ℝ,
      let Z := dilate (unitLength η θ) Z₀
      let R2 := unitLength η θ ^ 2
      let A := flowSize P Z R2
      let G : ℝ → Ω → ℝ := fun T => flowGain Z R2 0 T 0 0
      gammaZero η θ P Z = γ₀ ∧
      -- (a)
      (∀ b p : ℝ, 0 < b → 1 ≤ p →
        Tendsto (fun T => eLpNorm (fun ω => flowGain Z b 0 T 0 0 ω / T - γ₀ * Real.exp θ)
          (ENNReal.ofReal p) P) atTop (𝓝 0)) ∧
      -- (b)
      (∀ T : ℝ, 2 * R2 < T →
        -C ≤ γ₀ * Real.exp θ * T - ∫ ω, G T ω ∂P ∧
        γ₀ * Real.exp θ * T - ∫ ω, G T ω ∂P ≤ C * min (A T) ((T / R2) ^ (3 / 5 : ℝ)) ∧
        ∀ p : ℝ, 1 ≤ p → eLpNorm (fun ω => G T ω - γ₀ * Real.exp θ * T) (ENNReal.ofReal p) P ≤
          ENNReal.ofReal (Cp p * A T)) ∧
      -- (c)
      (∀ T z : ℝ, T₀ * R2 ≤ T → 0 ≤ z →
        ENNReal.ofReal (Real.exp (-C * (1 + z) ^ 2)) ≤
          P {ω | γ₀ * Real.exp θ * T + z * A T ≤ G T ω}) ∧
      -- (d)
      ∀ d p : ℝ, 0 < d → 1 ≤ p →
        Tendsto (fun t => eLpNorm (fun ω => diskLog Z t (d * Real.sqrt t) ω / t -
          γ₀ * Real.exp θ) (ENNReal.ofReal p) P) atTop (𝓝 0)

/-- **Theorem D, (1.15) along a sequence.** Along strengths `v_k → 0` along which the kernels in
units of `R_*` converge to `Z₀`: `γ(v_k) → γ₀ e^{-c_ρ}`, and the limits `e(T) = lim_k E[G_T]/T`
exist and `e(T) → γ₀ e^{-c_ρ}` as `T → ∞`. -/
def TheoremD.partExchange.Stmt : Prop :=
  ∀ (η : Mollifier) (v : ℕ → ℝ), (∀ k, 0 < v k) → Tendsto v atTop (𝓝 0) →
  ∀ (N : NoiseSequence) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z₀ : Flow Ω), IsRefLimitPoint η P Z₀ →
    FlowTendsto N.P (fun k => kernelFlow η (refCutoff (v k)) (v k) (N.ξ k)) P Z₀ →
    let γ := gammaZero η (thetaStar η) P Z₀ * Real.exp (-tuningConst η)
    Tendsto (fun k => velocity η (refCutoff (v k)) (v k) (N.P k) (N.ξ k)) atTop (𝓝 γ) ∧
    ∃ e : ℝ → ℝ, (∀ T, Tendsto (fun k => meanHeight η (refCutoff (v k)) (v k) (N.P k) (N.ξ k) T / T)
      atTop (𝓝 (e T))) ∧ Tendsto e atTop (𝓝 γ)

/-- **(1.15) from Tsai's facts.** With `γ = γ₀ e^{-c_ρ}`: for every `T ≥ 2` the limit
`e(T) = lim_{v→0} E[G_T]/T` exists (uniformly over the realisations of the noise) and
`e(T) → γ` as `T → ∞`. -/
def Tsai.exchange.Stmt : Prop :=
  ∀ η : Mollifier, TsaiFacts (thetaStar η) →
  ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] (Z₀ : Flow Ω₀),
    IsRefLimitPoint η P₀ Z₀ →
    let γ := gammaZero η (thetaStar η) P₀ Z₀ * Real.exp (-tuningConst η)
    ∃ eT : ℝ → ℝ, Tendsto eT atTop (𝓝 γ) ∧
    ∀ T : ℝ, 2 ≤ T → ∀ e : ℝ, 0 < e → ∃ v₀ : ℝ, 0 < v₀ ∧ ∀ v : ℝ, 0 < v → v < v₀ →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
      |meanHeight η (refCutoff v) v P ξ T / T - eT T| < e

/-- **`γ₀` does not depend on the mollifier**, from Tsai's facts at one `θ` (Theorem D). -/
def Tsai.mollifierIndependence.Stmt : Prop :=
  ∀ θ : ℝ, TsaiFacts θ →
  ∀ (η₁ η₂ : Mollifier) (Ω₁ Ω₂ : Type) [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (P₁ : Measure Ω₁) (P₂ : Measure Ω₂) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (Z₁ : Flow Ω₁) (Z₂ : Flow Ω₂),
    IsRefLimitPoint η₁ P₁ Z₁ → IsRefLimitPoint η₂ P₂ Z₂ →
    gammaZero η₁ (thetaStar η₁) P₁ Z₁ = gammaZero η₂ (thetaStar η₂) P₂ Z₂

/-- **Theorem C.** -/
theorem theoremC : TheoremC.Stmt := by
  sorry

/-- **Theorem C(a), second sentence**, from Tsai's facts. -/
theorem tsai_sizeFunction : Tsai.sizeFunction.Stmt := by
  sorry

/-- **Theorem D.** -/
theorem theoremD : TheoremD.Stmt := by
  sorry

/-- **Theorem D, (1.15) along a sequence.** -/
theorem theoremD_partExchange : TheoremD.partExchange.Stmt := by
  sorry

/-- **Theorem D, (1.15)**, from Tsai's facts. -/
theorem tsai_exchange : Tsai.exchange.Stmt := by
  sorry

/-- **Theorem D, independence of the mollifier**, from Tsai's facts. -/
theorem tsai_mollifierIndependence : Tsai.mollifierIndependence.Stmt := by
  sorry

end KPZChallenges.SHFFluct
