module

public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Paper 2 (strong coupling): the main results, stated from Mathlib alone

Armstrong and Loher, *Strong coupling for the KPZ equation in two space dimensions*: Theorems A, B and C,
Corollary 1.3 (the coupling at all scales), Corollary 5.22 (the velocity is negative) and Corollary 7.3 (all ends
at once, on the plane).

The file defines the plane and the torus, white noise, Brownian bridges, the kernel `K_{s,t}` of the equation with the
noise on a set of times and its gain `G_{s,t}`, the Feynman-Kac solution of the equation with a smooth cutoff,
stationary laws, the size `A(T)` of the fluctuations (Definition 1.1), the measurements of the coupling at a radius
(Definition 1.2), and the space in which the strong limits live (Section 1.4). Everything is in units of
`R_* = ε e^{2π/v}`, in which the cutoff is `ε = e^{-2π/v}` ((e.units), Section 1.2), except Corollary 1.3, which is
stated in the original units, as in the paper. The statements are the propositions `TheoremA.Stmt`, `TheoremB.Stmt`,
`AllScales.Stmt`, `TheoremC.Stmt`, `NegativeVelocity.Stmt` and `BoxPlane.Stmt`; the six theorems at the end of the
file assert them. The definitions are copies of those of the library `KPZ`, which proves the theorems: see
`Solution.lean`. References such as Section 2.1 and (e.KPZ) are to sections and equation labels of the paper.
-/

@[expose] public noncomputable section

namespace KPZChallenges.Strong

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Convolution InnerProductSpace Laplacian Topology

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

/-! ### Units -/
/-- The cutoff in units of `R_*`, `ε = e^{-2π/v}` ((e.units), Section 1.2: the paper takes `R_*` as the unit of length
and `R_*²` as the unit of time). Used for `v > 0`. -/
def starCutoff (v : ℝ) : ℝ :=
  Real.exp (-(2 * Real.pi / v))

/-- The length `R_* = ε e^{2π/v}` of (e.Rstar), at which the perturbative coupling becomes infinite, for the cutoff
`ε` in the original units. -/
def starRadius (v ε : ℝ) : ℝ :=
  ε * Real.exp (2 * Real.pi / v)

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

/-- The two-ended mass `e^{G^l_{s,t}(x,y)} = M^{[s+1,t-1]}_ω` for `ω = δ_{(x,y)}`, in `[0, ∞]`: the noise is switched
off during the first and the last unit of time ((e.K.intro), (e.FK.intro)). -/
def twoEndedMass (ξ : NoiseSpace l → Ω → ℝ) (s t : ℝ) (x y : Plane) (ω : Ω) : ℝ≥0∞ :=
  mass η d v ξ (Set.Icc (s + 1) (t - 1)) s t (Kernel.const Ω (Measure.dirac (x, y))) ω

/-- The gain `G^l_{s,t}(x,y) = log M^{[s+1,t-1]}_{δ_{(x,y)}}` of (e.G), (e.FK.intro), and `0` for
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
/-- The right side of (e.HC) before regularisation:
`y ↦ log ∫_{ℝ²} Π^{[s,t]}_{s,t}(x,y) e^{h(x)} dx` for `s < t`, and `h` itself for `t ≤ s`. -/
def evolve (ξ : NoiseSpace l → Ω → ℝ) (s t : ℝ) (h : Plane → ℝ) (ω : Ω) (y : Plane) : ℝ :=
  if s < t then
    Real.log (∫⁻ x, transitionKernel η d v ξ (Set.Icc s t) s t x y ω *
      ENNReal.ofReal (Real.exp (h x))).toReal
  else h y

/-- The flow `H_t` of (e.KPZ) at time `t` from the height `h` at time `s`, at the sample point
`ω`: the continuous function that agrees with (e.HC) (`evolve`) on the fixed countable dense set
`denseSeq Plane`, and `0` if there is none (`toHeight`). -/
def flow (ξ : NoiseSpace l → Ω → ℝ) (s t : ℝ) (h : Height) (ω : Ω) : Height :=
  toHeight (evolve η d v ξ s t h ω)

/-- The increment `W_t(x) - W_s(x) = ξ(1_{[s,t]} √v η_d^l(x - ·))` of the noise primitive of
(e.KPZ), as the noise integrated along the constant path at `x`. -/
def noiseField (ξ : NoiseSpace l → Ω → ℝ) (s t : ℝ) (x : Plane) (ω : Ω) : ℝ :=
  ξ (pathProfile η d v l (Set.Icc s t) (ContinuousMap.const ℝ x)) ω

/-- `H` is a solution of (e.KPZ) on `[s, ∞)` with the noise `ξ` under `P` and initial height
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
  /-- (e.KPZ) integrated on `[r, t]`, `s < r ≤ t`, almost surely for every `x`. -/
  equation : ∀ r t, s < r → r ≤ t → ∀ᵐ ω ∂P, ∀ x,
    H t ω x = H r ω x +
      (∫ q in r..t, (Δ (H q ω : Plane → ℝ) x + ‖fderiv ℝ (H q ω) x‖ ^ 2
        - pairPotential η d v 0) / 2) + noiseField η d v ξ r t x ω
end

/-! ### The size of the fluctuations -/
/-- The smoothed height `F_s(H, x) = log ∫ p_s(x - y) e^{H(y)} dy`. -/
def smoothedHeight (s : ℝ) (H : Plane → ℝ) (x : Plane) : ℝ :=
  Real.log (∫ y, heatKernel s (x - y) * Real.exp (H y))

/-- The size of the fluctuations of the two-ended height, `A^l(r) = 1 + sd[G^l_{s,t}(x,y)]` for
`t - s = r`, evaluated at `(s, t, x, y) = (0, r, 0, 0)`. -/
def twoEndedGrowthSize (η : Mollifier) (d v : ℝ) {l : ℝ≥0∞} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (ξ : NoiseSpace l → Ω → ℝ) (r : ℝ) : ℝ :=
  1 + Real.sqrt (variance (twoEndedHeight η d v ξ 0 r 0 0) P)

/-- The size of the fluctuations, Definition 1.1, in units of `R_*`, on the plane:
`A(T) = 1 + Var[G_T]^{1/2}` for `T ≥ 2`, with `G_T = G_{0,T}(0,0)` the gain at the cutoff `ε = e^{-2π/v}`, and
`A(T) = 1` for `T < 2` (the paper uses `1 ≤ T < 2`). It is computed for the given white noise `ξ` under `P`; its law,
hence `A`, does not depend on that choice. -/
def size (η : Mollifier) (v : ℝ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ξ : NoiseSpace ⊤ → Ω → ℝ) (T : ℝ) : ℝ :=
  if T < 2 then 1 else twoEndedGrowthSize η (starCutoff v) v P ξ T

/-! ### Stationary laws -/
section
variable (η : Mollifier) (d v : ℝ)
/-- `μ` is a stationary law of (e.KPZ) on `𝕋_l` modulo constants. -/
def IsStationaryLaw (l : ℝ≥0∞) (μ : Measure Height) : Prop :=
  IsProbabilityMeasure μ ∧ (∀ᵐ h : Height ∂μ, IsPeriodic l h ∧ cellMean l h = 0) ∧
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
  ∀ H₀ : Ω → Height, Measurable H₀ → P.map H₀ = μ →
    Indep (MeasurableSpace.comap H₀ inferInstance) (noiseSigma ξ (Set.Ici 0 ×ˢ Set.univ)) P →
  ∀ t : ℝ, 0 < t → P.map (fun ω => center l (flow η d v ξ 0 t (H₀ ω) ω)) = μ

/-- `H` is a stationary solution of (e.KPZ) on all of `ℝ` with the noise `ξ` under `P`,
normalised by `⟨H_0⟩ = 0`. -/
structure IsStationarySolution {l : ℝ≥0∞} {Ω : Type*} [MeasurableSpace Ω]
    (ξ : NoiseSpace l → Ω → ℝ) (P : Measure Ω) (H : ℝ → Ω → Height) : Prop where
  /-- Each `H_t` is a random variable. -/
  measurable : ∀ t, Measurable (H t)
  /-- `H` solves (e.KPZ) from every time `-n`. -/
  solves : ∀ n : ℕ, IsKPZSolution η d v ξ P (-(n : ℝ)) (H (-(n : ℝ))) H
  /-- The centred height has a stationary law at every time. -/
  law : ∀ t, IsStationaryLaw η d v l (P.map fun ω => center l (H t ω))
  /-- The centred height at time `t` is almost surely a function of the noise at times `≤ t`. -/
  past : ∀ t, ∃ φ : Ω → Height,
    Measurable[noiseSigma ξ (Set.Iic t ×ˢ Set.univ)] φ ∧ (fun ω => center l (H t ω)) =ᵐ[P] φ
  /-- The flow carries `H_s` to `H_t`. -/
  flow : ∀ s t, s < t → ∀ᵐ ω ∂P, H t ω = KPZChallenges.Strong.flow η d v ξ s t (H s ω) ω
  /-- `⟨H_0⟩ = 0`. -/
  normalised : ∀ᵐ ω ∂P, cellMean l (H 0 ω) = 0
end

/-! ### The maximiser and conditional variances -/
section
variable (η : Mollifier) (d v : ℝ) {l : ℝ≥0∞} {Ω : Type*} [MeasurableSpace Ω]
/-- The maximiser `m^x_s(h)` of (e.F), lifted to the plane: the measure with density
`p_s(x - y) e^{h(y) - F_s(h,x)}`. -/
def maximiser (s : ℝ) (h : Plane → ℝ) (x : Plane) : Measure Plane :=
  volume.withDensity fun y =>
    ENNReal.ofReal (heatKernel s (x - y) * Real.exp (h y - smoothedHeight s h x))

/-- `Var[Φ(H_t) | H_0 = h]`: the variance over the noise of `Φ(flow 0 t h)` at a fixed initial
height `h`. -/
def condVariance (P : Measure Ω) (ξ : NoiseSpace l → Ω → ℝ) (t : ℝ) (Φ : Height → ℝ)
    (h : Height) : ℝ :=
  Var[fun ω => Φ (flow η d v ξ 0 t h ω); P]
end

/-! ### The measurements at a radius (Definition 1.2) -/
section
/-- The linear covariance per unit noise strength of two smoothed heights,
`∫_0^t (ρ_d ∗ p^l_{2(1+r)})(y) dr`, with the heat kernel periodised over `lℤ²`. -/
def linearSmoothedCovariance (η : Mollifier) (d : ℝ) (l : ℝ≥0∞) (t : ℝ) (y : Plane) : ℝ :=
  ∫ r in (0 : ℝ)..t, ∫ z,
    rescale d η.autocorr z * periodize l (heatKernel (2 * (1 + r))) (y - z)

/-- The spread `N_R` of (e.N) in units of `R`, for a law `μ` of the height `H_0`:
`N_R = (log 2)⁻¹ ∫_1^2 E[∫ |y|²/(2s) m_s(y) dy] ds/s`, with `m_s` the maximiser at the origin. -/
def spread (μ : Measure Height) : ℝ :=
  (Real.log 2)⁻¹ * ∫ s in (1 : ℝ)..2,
    (∫ h, ∫ y, ‖y‖ ^ 2 / (2 * s) ∂maximiser s h 0 ∂μ) / s

variable {l : ℝ≥0∞} {Ω : Type*} [MeasurableSpace Ω]
/-- The variance `V_R` of (e.V) in units of `R` (cutoff `d = ε/R`, side `l = L/R`, so that the observation time `R²`
becomes `1`): `E[Var[F_1(H_1, 0) | H_0]]`, with `H_0` of law `μ` and the noise `ξ` under `P`, divided by
`∫_1^2 (ρ_d ∗ p_{2s})(0) ds`, with the heat kernel of the torus. -/
def pointVariance (η : Mollifier) (d v : ℝ) (μ : Measure Height) (P : Measure Ω)
    (ξ : NoiseSpace l → Ω → ℝ) : ℝ :=
  (linearSmoothedCovariance η d l 1 0)⁻¹ *
    ∫ h, condVariance η d v P ξ 1 (fun h => smoothedHeight 1 h 0) h ∂μ

/-- The effective noise `Q_R` of (e.Q) in units of `R`: `l² E[Var[⟨F_1(H_1, ·)⟩ | H_0]]`, where `⟨·⟩` is the average
over the torus and `l² = L²/R²`. -/
def measuredNoise (η : Mollifier) (d v : ℝ) (μ : Measure Height) (P : Measure Ω)
    (ξ : NoiseSpace l → Ω → ℝ) : ℝ :=
  l.toReal ^ 2 * ∫ h, condVariance η d v P ξ 1 (fun h => cellMean l (smoothedHeight 1 h)) h ∂μ

/-- The effective coupling `g_R = Q_R / N_R³` of (e.Q). -/
def measuredCoupling (η : Mollifier) (d v : ℝ) (μ : Measure Height) (P : Measure Ω)
    (ξ : NoiseSpace l → Ω → ℝ) : ℝ :=
  measuredNoise η d v μ P ξ / spread μ ^ 3
end

/-! ### The mean height and the velocity -/
section
variable (η : Mollifier) (d v : ℝ) {Ω : Type*} [MeasurableSpace Ω]
/-- The mean `E[G_t]` of the gain `G_t = G_{0,t}(0,0)` on the plane. -/
def meanHeight (P : Measure Ω) (ξ : NoiseSpace ⊤ → Ω → ℝ) (t : ℝ) : ℝ :=
  ∫ ω, twoEndedHeight η d v ξ 0 t 0 0 ω ∂P

/-- The velocity `γ = lim_{t→∞} t⁻¹ E[G_t]` of (e.mean) (real `t`). It is Mathlib's `limUnder`, an arbitrary real
number where the limit does not exist; the statements below that use it also assert that the limit exists. -/
def velocity (P : Measure Ω) (ξ : NoiseSpace ⊤ → Ω → ℝ) : ℝ :=
  limUnder atTop fun t : ℝ => meanHeight η d v P ξ t / t

/-- The height `H_{s,t}(x,y) = G_{s,t}(x,y) + log p_{t-s}(y-x)` of (e.H.two), (e.G): the logarithm of the kernel. -/
def freeHeight {l : ℝ≥0∞} (ξ : NoiseSpace l → Ω → ℝ) (s t : ℝ) (x y : Plane) (ω : Ω) : ℝ :=
  twoEndedHeight η d v ξ s t x y ω + Real.log (heatKernel (t - s) (y - x))
end

/-! ### The spatial scale -/
section
variable {Ω : Type*} [MeasurableSpace Ω]
/-- The distance `𝓇(t) = √(t A(t))` of (e.r) on the plane, `A(t) = 1 + sd[G_t]` for `t ≥ 2`. -/
def growthRadius (η : Mollifier) (d v : ℝ) (P : Measure Ω) (ξ : NoiseSpace ⊤ → Ω → ℝ) (t : ℝ) :
    ℝ :=
  Real.sqrt (t * twoEndedGrowthSize η d v P ξ t)
end

/-! ### The space of the limits -/
/-- The time pairs `s < t` of the first field. -/
abbrev OrderedTimes := {st : ℝ × ℝ // st.1 < st.2}

/-- A spatial slice of the two-ended field, with the compact-open topology
(the proof of the theorem on strong limits, `t.limit` of Section 8). -/
abbrev KernelSlice := C(Plane × Plane, ℝ)

/-- The two-ended field on its open time domain, with the compact-open topology. -/
abbrev Landscape := C(OrderedTimes × (Plane × Plane), ℝ)

/-- The height field with the compact-open topology. -/
abbrev LimitHeight := C(ℝ × Plane, ℝ)

/-- Evaluation of `𝓛_{s,t}(x,y)` (Section 1.4). -/
def landscapeValue (L : Landscape) (s t : ℝ) (hst : s < t) (x y : Plane) : ℝ :=
  L (⟨(s, t), hst⟩, (x, y))

/-- Restrict `𝓛` to an ordered time pair (the proof of the theorem on strong limits, `t.limit` of Section 8). -/
def kernelSlice (L : Landscape) (st : OrderedTimes) : KernelSlice :=
  L.comp ⟨fun z => (st, z), by fun_prop⟩

/-- Restrict `h` to time `t` (the proof of the theorem on strong limits, `t.limit` of Section 8). -/
def limitHeightSlice (h : LimitHeight) (t : ℝ) : C(Plane, ℝ) :=
  h.comp ⟨fun x => (t, x), by fun_prop⟩

/-- `a` is the maximum value of `f`, and the maximum is attained (Section 1.4). -/
def IsAttainedMax {α : Type*} (f : α → ℝ) (a : ℝ) : Prop :=
  (∀ x, f x ≤ a) ∧ ∃ x, f x = a

/-- The pathwise attraction identity, with both maxima attained and the time arguments in their
domain (Theorem C). -/
def AttractsOn (L : Landscape) (h : LimitHeight) (E : Set (ℝ × Plane))
    (T : ℝ) (f : C(Plane, ℝ)) : Prop :=
  ∃ hT : -T < 0, ∃ a : ℝ,
    IsAttainedMax (fun y => f y + landscapeValue L (-T) 0 hT y 0) a ∧
    ∀ z ∈ E, ∃ hz : -T < z.1,
      IsAttainedMax (fun y => f y + landscapeValue L (-T) z.1 hz y z.2) (h z + a)

/-- The growth envelope in the quantitative attraction statement (Theorem C). -/
def HasAttractionGrowth (T : ℝ) (f : C(Plane, ℝ)) : Prop :=
  ∀ x, |f x - f 0| ≤ T ^ (1 / 50 : ℝ) * (1 + ‖x‖) ^ (9 / 10 : ℝ)

/-- `f = o(|x|)` at spatial infinity (Theorem C). -/
def IsSublinear (f : C(Plane, ℝ)) : Prop :=
  Tendsto (fun x => |f x| / ‖x‖) (cocompact Plane) (𝓝 0)

/-! ### The range of the cutoff and the noise strength -/
/-- The window (e.window) of Section 2.1 with the constant `C₀` (`V'` in the paper), for the cutoff `d` and the
strength `v`: `0 < d ≤ 1`, `0 < v ≤ C₀` and `|1/v - (2π)⁻¹ log(1/d)| ≤ C₀`. -/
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
/-- One equation in a sequence of Section 1.4 (cutoff, strength, torus side and time `T`). Planar and torus noises
can live on different spaces. The planar law gives `A` and `γ`, the torus law gives the field.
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
  /-- `L ≥ 8` (Section 2.1). -/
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
  /-- The parameters lie in the window (e.window). -/
  window : TwoSidedWindow Cw d v
  /-- Duration of one unit of scaled time. -/
  T : ℝ

attribute [instance] KernelScale.mp KernelScale.m KernelScale.probPp KernelScale.probP
variable {Cw : ℝ}
/-- The planar fluctuation size for the equation of this scale (Section 1.4). -/
def KernelScale.size (S : KernelScale Cw) (η : Mollifier) (t : ℝ) : ℝ :=
  twoEndedGrowthSize η S.d S.v S.Pp S.ξp t

/-- The planar distance scale (Section 1.4). -/
def KernelScale.radius (S : KernelScale Cw) (η : Mollifier) : ℝ :=
  growthRadius η S.d S.v S.Pp S.ξp S.T

/-- `T → ∞` and `L/𝓇(T) → ∞` along the sequence (Section 1.4). Finite prefix restrictions do not affect
either limit. -/
def IsJointScaling (η : Mollifier) (S : ℕ → KernelScale Cw) : Prop :=
  Tendsto (fun n => (S n).T) atTop atTop ∧
  Tendsto (fun n => (S n).side.toReal / (S n).radius η) atTop atTop

/-- The prelimit `𝓛^T_{s,t}` of (e.rescaled), with `H_{s,t}` the height of the torus.
It represents the specified kernel when `T(t-s) ≥ 2`. -/
def KernelScale.landscape (S : KernelScale Cw) (η : Mollifier) (s t : ℝ) (x y : Plane)
    (ω : S.Ω) : ℝ :=
  (freeHeight η S.d S.v S.ξ (S.T * s) (S.T * t) (S.radius η • x) (S.radius η • y) ω -
      velocity η S.d S.v S.Pp S.ξp * (S.T * (t - s))) / S.size η S.T
end

/-! ### Strong limits -/
section
variable {η : Mollifier} {Cw : ℝ}
/-- The prelimit data for one equation of a sequence of Section 1.4, with the stationary solution of Section 2.1 as
part of the data. The
library proves that it exists (`KPZ.Foundations.stationarySolution`). -/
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

/-- Turn the spatial slice of `𝓛^T` into an element of the compact-open space (the proof of the theorem on strong
limits, `t.limit` of Section 8). The continuity branch always applies on `T(t-s) ≥ 2`: the gain is convex up to a
quadratic term. In a fixed finite list the time-duration guard holds eventually. -/
def KernelScale.continuousSlice (S : KernelScale Cw) (η : Mollifier) (st : OrderedTimes)
    (ω : S.Ω) : KernelSlice :=
  open Classical in
  if 2 ≤ S.T * (st.1.2 - st.1.1) then
    let f := fun z : Plane × Plane => S.landscape η st.1.1 st.1.2 z.1 z.2 ω
    if hf : Continuous f then ⟨f, hf⟩ else 0
  else 0

/-- The spatial slice `h^T_t` of (e.rescaled).
The continuous branch applies almost surely by periodicity and heat smoothing. -/
def StationaryScale.heightSlice (S : StationaryScale η Cw) (t : ℝ)
    (ω : S.toKernelScale.Ω) : Height :=
  toHeight fun x =>
    (smoothedHeight 1 (S.H (S.T * t) ω) (S.toKernelScale.radius η • x) -
      smoothedHeight 1 (S.H 0 ω) 0 -
        velocity η S.d S.v S.Pp S.ξp * (S.T * t)) / S.toKernelScale.size η S.T

/-- Convergence jointly at finite lists of time pairs and single times, locally uniformly in
space (Section 1.4, and the proof of the theorem on strong limits, `t.limit` of Section 8). The two lists have
independent lengths. The law of a prelimit coordinate is the law on that equation's own probability space. -/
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

/-! ### Attraction and invariant laws -/
/-- The linear height of slope `e`. -/
def linearHeight (e : Plane) : Height :=
  ⟨fun x => ⟪e, x⟫_ℝ, by fun_prop⟩

/-- The centered update `sup_y(f(y)+K(y,x))` minus its value at zero
(Theorem C), with both finiteness and attainment explicit. -/
def IsCenteredMaxUpdate (K : KernelSlice) (f g : Height) : Prop :=
  g 0 = 0 ∧ ∃ a : ℝ, ∀ x, IsAttainedMax (fun y => f y + K (y, x)) (g x + a)

/-- An invariant law for the one-unit limit transition, on normalized heights in the specified
growth class (Theorem C).
The input law and the kernel slice law are sampled independently on their product. A measurable
version of the update represents the maxima almost surely and preserves the law. This definition
does not assign a real value to an infinite supremum. -/
def IsLimitInvariantLaw (κ : Measure KernelSlice) (admissible : Height → Prop)
    (μ : Measure Height) : Prop :=
  IsProbabilityMeasure μ ∧ (∀ᵐ f ∂μ, f 0 = 0 ∧ admissible f) ∧
  ∃ U : KernelSlice × Height → Height, Measurable U ∧
    (∀ᵐ z ∂κ.prod μ, IsCenteredMaxUpdate z.1 z.2 (U z)) ∧ (κ.prod μ).map U = μ

/-- The law of the transition on `[0,1]` used in the invariant law clauses
(Theorem C). -/
def limitUnitLaw {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (Z : Ω → Landscape × LimitHeight) : Measure KernelSlice :=
  P.map (fun ω => kernelSlice (Z ω).1 ⟨(0, 1), zero_lt_one⟩)

/-- The almost sure pathwise clause of Theorem C, also used in the statement for every slope. -/
def AttractsSublinearPerturbations (L : Landscape) (h : LimitHeight) (e : Plane) : Prop :=
  ∀ E : Set (ℝ × Plane), IsCompact E →
    ∀ f : Height, IsSublinear (f - linearHeight e) →
      ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T ≥ T₀, AttractsOn L h E T f


/-! ### Strong limits in units of `R_*` -/
/-- A strong limit for strengths `v ≤ V` (Section 1.4): `(𝓛, h)` is a limit along a sequence of stationary
solutions with cutoff `e^{-2π/v}` and `v ≤ V` (`StrongLimitAlong`, which includes `T → ∞` and `L/𝓇(T) → ∞`). The
strength may vary along the sequence and may tend to zero. The sequence type carries the window (e.window) with
`V' = max V 1`; with the cutoff `e^{-2π/v}` and `0 < v ≤ V` it always holds (Section 2.1), so it is no restriction. -/
def IsStarStrongLimit (η : Mollifier) (V : ℝ) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Z : Ω → Landscape × LimitHeight) : Prop :=
  ∃ S : ℕ → StationaryScale η (max V 1), StrongLimitAlong P Z S ∧
    ∀ n, (S n).d = starCutoff (S n).v ∧ (S n).v ≤ V

/-! ### The statements -/
/-- **Theorem A** (Growth of the fluctuations). For every `V > 0` there are `δ ∈ (0, 1/4)` and `C < ∞`, depending only
on `V` and `ρ`, such that for all `0 < v ≤ V` and all `T ≥ S ≥ 1`, `C⁻¹ (T/S)^δ ≤ A(T)/A(S) ≤ C (T/S)^{1/2-δ}`.

Here `ρ = η ∗ η̌` is given by the mollifier `η`; `A` is `size`, computed for any white noise on the plane; `C < ∞` is
written `1 ≤ C`. The constants are chosen before the noise and before `v, S, T`. -/
def TheoremA.Stmt : Prop :=
  ∀ η : Mollifier, ∀ V : ℝ, 0 < V →
    ∃ δ C : ℝ, 0 < δ ∧ δ < 1 / 4 ∧ 1 ≤ C ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ξ : NoiseSpace ⊤ → Ω → ℝ), IsWhiteNoise ⊤ ξ P →
      ∀ v : ℝ, 0 < v → v ≤ V →
      ∀ S T : ℝ, 1 ≤ S → S ≤ T →
        C⁻¹ * (T / S) ^ δ ≤ size η v P ξ T / size η v P ξ S ∧
        size η v P ξ T / size η v P ξ S ≤ C * (T / S) ^ (1 / 2 - δ)

/-- **Theorem B** (The measurements at strong coupling). For every `V > 0` there is `C < ∞`, depending only on `V` and
`ρ`, such that for `0 < v ≤ V`, `R ≥ 1` and `L ≥ C 𝓇(R²)` the four numbers `N_R/A(R²)`, `V_R/A(R²)²`, `Q_R/A(R²)³`
and `g_R` lie between `C⁻¹` and `C`.

At the radius `R` the measurements use the cutoff `e^{-2π/v}/R` and the side `l = L/R`, for every stationary law `μ`
with these parameters and every regular white noise `ξl` on that torus; `A` is `size`, computed with any white noise
`ξ` on the plane, and `𝓇(T) = √(T A(T))` ((e.r)). -/
def TheoremB.Stmt : Prop :=
  ∀ (η : Mollifier) (V : ℝ), 0 < V → ∃ C : ℝ, 1 ≤ C ∧
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : NoiseSpace ⊤ → Ω → ℝ), IsWhiteNoise ⊤ ξ P →
  ∀ (l : ℝ≥0∞) (Ωl : Type) [MeasurableSpace Ωl] (Pl : Measure Ωl) [IsProbabilityMeasure Pl]
    (ξl : NoiseSpace l → Ωl → ℝ), IsRegularWhiteNoise l ξl Pl →
  ∀ (v R L : ℝ), 0 < v → v ≤ V → 1 ≤ R → l = ENNReal.ofReal (L / R) →
    let A := size η v P ξ (R ^ 2)
    let d := starCutoff v / R
    C * Real.sqrt (R ^ 2 * A) ≤ L →
    ∀ μ : Measure Height, IsStationaryLaw η d v l μ →
    spread μ / A ∈ Set.Icc C⁻¹ C ∧
    pointVariance η d v μ Pl ξl / A ^ 2 ∈ Set.Icc C⁻¹ C ∧
    measuredNoise η d v μ Pl ξl / A ^ 3 ∈ Set.Icc C⁻¹ C ∧
    measuredCoupling η d v μ Pl ξl ∈ Set.Icc C⁻¹ C

/-- **Corollary 1.3** (The coupling at all scales), in the original units. For every `V > 0` there is `C < ∞`,
depending only on `V` and `ρ`, such that for `0 < v ≤ V` and `R ≥ ε`,
`|1/g_R − (1/v − (2π)⁻¹ log(R/ε))_+| ≤ C`, provided that `L ≥ CR` if `R ≤ R_*`, and `L ≥ C R_* 𝓇((R/R_*)²)` if
`R ≥ R_*`.

`ε > 0` is the cutoff and `R_* = ε e^{2π/v}` is `starRadius v ε`. At the radius `R` the measurements use the cutoff
`ε/R` and the side `l = L/R`, for every stationary law `μ` and every regular white noise `ξl` on that torus;
`𝓇(T) = √(T A(T))` with `A = size` (in units of `R_*`), computed with any white noise `ξ` on the plane. The conclusion
also says `g_R > 0`, so that `1/g_R` is a true inverse (in Lean `0⁻¹ = 0`). -/
def AllScales.Stmt : Prop :=
  ∀ (η : Mollifier) (V : ℝ), 0 < V → ∃ C : ℝ, 1 ≤ C ∧
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : NoiseSpace ⊤ → Ω → ℝ), IsWhiteNoise ⊤ ξ P →
  ∀ (l : ℝ≥0∞) (Ωl : Type) [MeasurableSpace Ωl] (Pl : Measure Ωl) [IsProbabilityMeasure Pl]
    (ξl : NoiseSpace l → Ωl → ℝ), IsRegularWhiteNoise l ξl Pl →
  ∀ (v ε R L : ℝ), 0 < v → v ≤ V → 0 < ε → ε ≤ R → l = ENNReal.ofReal (L / R) →
    let Rs := starRadius v ε
    (R ≤ Rs → C * R ≤ L) →
    (Rs ≤ R → C * Rs * Real.sqrt ((R / Rs) ^ 2 * size η v P ξ ((R / Rs) ^ 2)) ≤ L) →
    ∀ μ : Measure Height, IsStationaryLaw η (ε / R) v l μ →
    let g := measuredCoupling η (ε / R) v μ Pl ξl
    0 < g ∧ |g⁻¹ - max (1 / v - (2 * Real.pi)⁻¹ * Real.log (R / ε)) 0| ≤ C

/-- **Theorem C** (Uniqueness of the stationary height in every strong limit). Let `(𝓛, h)` be a strong limit. Almost
surely, for every compact set `E ⊂ ℝ × ℝ²` and every continuous `f` with `f(x) = o(|x|)` there is `T₀ < ∞` such that
`h^{f,T}_t(x) - h^{f,T}_0(0) = h_t(x)` for all `(t,x) ∈ E` and `T ≥ T₀`. For each `E` there are `C, c > 0`, which do
not depend on the strong limit, such that for every `S ≥ 1` (the paper: `S ≥ C`, which is contained), with probability
at least `1 - CS^{-c}`, the identity holds for all `T ≥ S` and all continuous `f` with
`|f(x) - f(0)| ≤ T^{1/50}(1+|x|)^{9/10}`. Consequently the law of `h₀` is the only law on continuous `f` with
`f(0) = 0` and `f(x) = o(|x|)` that is invariant, modulo constants, under `f ↦ max_y {f(y) + 𝓛_{0,1}(y, ·)}` with `𝓛`
independent of `f`. Moreover the law of `𝓛` determines the law of `(𝓛, h)`.

The strong limits are those in units of `R_*` with `v ≤ V` (`IsStarStrongLimit`); `C, c` depend on `η`, `V` and `E`
only. -/
def TheoremC.Stmt : Prop :=
  ∀ η : Mollifier, ∀ V : ℝ, 0 < V →
    (∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (Z : Ω → Landscape × LimitHeight), IsStarStrongLimit η V P Z →
      ∀ᵐ ω ∂P, AttractsSublinearPerturbations (Z ω).1 (Z ω).2 0) ∧
    (∀ E : Set (ℝ × Plane), IsCompact E → ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (Z : Ω → Landscape × LimitHeight), IsStarStrongLimit η V P Z →
        ∀ S ≥ (1 : ℝ), ∃ A : Set Ω, NullMeasurableSet A P ∧
          P Aᶜ ≤ ENNReal.ofReal (C * S ^ (-c)) ∧
          ∀ ω ∈ A, ∀ T ≥ S, ∀ f : Height, HasAttractionGrowth T f →
            AttractsOn (Z ω).1 (Z ω).2 E T f) ∧
    (∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (Z : Ω → Landscape × LimitHeight), IsStarStrongLimit η V P Z →
      let μ := P.map (fun ω => limitHeightSlice (Z ω).2 0)
      IsLimitInvariantLaw (limitUnitLaw P Z) IsSublinear μ ∧
      ∀ ν, IsLimitInvariantLaw (limitUnitLaw P Z) IsSublinear ν → ν = μ) ∧
    ∀ (Ω Ω' : Type) [MeasurableSpace Ω] [MeasurableSpace Ω']
      (P : Measure Ω) (P' : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure P']
      (Z : Ω → Landscape × LimitHeight) (Z' : Ω' → Landscape × LimitHeight),
      IsStarStrongLimit η V P Z → IsStarStrongLimit η V P' Z' →
      P.map (fun ω => (Z ω).1) = P'.map (fun ω => (Z' ω).1) → P.map Z = P'.map Z'

/-- **Corollary 5.22** (The velocity). There are `C, c > 0`, depending only on `V` and `ρ`, such that `-C ≤ γ ≤ -c`
for all `0 < v ≤ V`.

Here `γ = lim_{T→∞} T⁻¹ E[G_T]` ((e.mean)) is `velocity`, in units of `R_*`, on the plane, computed for any white
noise; the existence of the limit is part of the conclusion, so that `velocity` is not a junk value. -/
def NegativeVelocity.Stmt : Prop :=
  ∀ η : Mollifier, ∀ V : ℝ, 0 < V →
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ξ : NoiseSpace ⊤ → Ω → ℝ), IsWhiteNoise ⊤ ξ P →
      ∀ v : ℝ, 0 < v → v ≤ V →
        Tendsto (fun T => meanHeight η (starCutoff v) v P ξ T / T) atTop
          (𝓝 (velocity η (starCutoff v) v P ξ)) ∧
        -C ≤ velocity η (starCutoff v) v P ξ ∧ velocity η (starCutoff v) v P ξ ≤ -c

/-- **Corollary 7.3** (All ends at once, on the plane). For `t ≥ 2`, `α > 0` and `1 ≤ p < ∞`,
`‖sup_{x,y ∈ ℝ²} |G_{0,t}(𝓇(t)x, 𝓇(t)y) - γt| / (1+|x|+|y|)^α‖_p ≤ C(p,α) A(t)`.

In units of `R_*`, for `0 < v ≤ V`, on the plane, for any white noise; `C` depends on `η`, `V`, `α`, `p` only;
`A = size`, `𝓇(t) = √(t A(t))` is `growthRadius`, `γ = velocity`. The supremum is taken in `[0, ∞]`, and the conclusion
includes that it lies in `L^p`. -/
def BoxPlane.Stmt : Prop :=
  ∀ (η : Mollifier) (V : ℝ), 0 < V →
  ∀ (α p : ℝ), 0 < α → 1 ≤ p → ∃ C : ℝ, 0 < C ∧
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : NoiseSpace ⊤ → Ω → ℝ), IsWhiteNoise ⊤ ξ P →
  ∀ v : ℝ, 0 < v → v ≤ V → ∀ t : ℝ, 2 ≤ t →
    let r := growthRadius η (starCutoff v) v P ξ t
    let X := fun ω => ⨆ x : Plane, ⨆ y : Plane, ENNReal.ofReal
      (|twoEndedHeight η (starCutoff v) v ξ 0 t (r • x) (r • y) ω -
          velocity η (starCutoff v) v P ξ * t| / (1 + ‖x‖ + ‖y‖) ^ α)
    MemLp X (ENNReal.ofReal p) P ∧
      eLpNorm X (ENNReal.ofReal p) P ≤ ENNReal.ofReal (C * size η v P ξ t)

/-- **Theorem A**: the growth of the fluctuations. -/
theorem theoremA : TheoremA.Stmt := by
  sorry

/-- **Theorem B**: the measurements at strong coupling. -/
theorem theoremB : TheoremB.Stmt := by
  sorry

/-- **Corollary 1.3**: the coupling at all scales. -/
theorem allScales : AllScales.Stmt := by
  sorry

/-- **Theorem C**: uniqueness of the stationary height in every strong limit. -/
theorem theoremC : TheoremC.Stmt := by
  sorry

/-- **Corollary 5.22**: the velocity is negative. -/
theorem negativeVelocity : NegativeVelocity.Stmt := by
  sorry

/-- **Corollary 7.3**: all ends at once, on the plane. -/
theorem boxPlane : BoxPlane.Stmt := by
  sorry

end KPZChallenges.Strong
