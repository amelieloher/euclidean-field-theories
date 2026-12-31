module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.ProductMeasure

/-!
# The main theorems of paper 1, stated from Mathlib alone

Armstrong and Loher, *Weak coupling for the KPZ equation in two space dimensions* (paper 1, the directory
`paper-weak/`): Theorems A and B.

The file defines the plane and the torus, white noise, the Feynman–Kac solution of the equation with
a smooth cutoff, stationary laws, the measurements of Definition 1.1 at a radius, the running
coupling, and the measurements of Section 3.2 read from the dynamics. The statements are the
propositions `TheoremA.Stmt` and `TheoremB.Stmt`; the two theorems at the end of the file assert
them. The definitions are copies of those of the library `KPZ`, which proves the theorems: see
`Solution.lean`. References such as Section 3.2 and Definition 1.1 are to sections and statements
of paper 1.

Units. As in the paper's own reduction ("by scaling we may take `R` as the unit of length",
Section 3.2), every measurement at the radius `R` is computed in units of `R`: the cutoff is
`d = ε/R`, the torus has the side `l = L/R`, and the observation time `R²` becomes `1`.
-/

@[expose] public noncomputable section

namespace KPZChallenges.Weak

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

/-! ### The problem for two particles (Section 2.6) -/
section
open scoped ContDiff
/-- The energy `∫_{B_1} (|∇f|² - w f²)` of `f` in the open unit disk, `w = v ρ_d`. -/
def diskEnergy (η : Mollifier) (d v : ℝ) (f : Plane → ℝ) : ℝ :=
  ∫ z in Metric.ball (0 : Plane) 1, (‖gradient f z‖ ^ 2 - pairPotential η d v z * f z ^ 2)

/-- `C_c^∞(B_1)`: smooth functions whose support is a compact subset of the open unit disk
(the support is closed in the plane, hence compact if it lies in the open disk, so
`tsupport φ ⊆ B_1` suffices). -/
def smoothDiskVariations : Set (Plane → ℝ) :=
  {φ | ContDiff ℝ ∞ φ ∧ tsupport φ ⊆ Metric.ball 0 1}

/-- The value `-inf {∫_{B_1}(|∇f|² - w f²) : f - 1 ∈ C_c^∞(B_1)}` of the problem for two
particles (Section 2.6), in units of the radius: at cutoff `d = ε/R`, with `w = v ρ_d` not
periodised, it is the coupling `u_R` of that section. -/
def referenceCoupling (η : Mollifier) (d v : ℝ) : ℝ :=
  -sInf ((fun φ => diskEnergy η d v (1 + φ)) '' smoothDiskVariations)

/-- The coupling at the cutoff radius, `u_ε` (`R = ε`, so `d = 1`): a function of `v` and `η` alone. -/
def cutoffCoupling (η : Mollifier) (v : ℝ) : ℝ := referenceCoupling η 1 v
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
/-- The right side of the Feynman–Kac formula (Section 8.1) before regularisation:
`y ↦ log ∫_{ℝ²} Π^{[s,t]}_{s,t}(x,y) e^{h(x)} dx` for `s < t`, and `h` itself for `t ≤ s`. -/
def evolve (ξ : NoiseSpace l → Ω → ℝ) (s t : ℝ) (h : Plane → ℝ) (ω : Ω) (y : Plane) : ℝ :=
  if s < t then
    Real.log (∫⁻ x, transitionKernel η d v ξ (Set.Icc s t) s t x y ω *
      ENNReal.ofReal (Real.exp (h x))).toReal
  else h y

/-- The flow `H_t` of the equation (Section 1.1) at time `t` from the height `h` at time `s`, at the sample point
`ω`: the continuous function that agrees with the Feynman–Kac formula (`evolve`) on the fixed countable dense set
`denseSeq Plane`, and `0` if there is none (`toHeight`). -/
def flow (ξ : NoiseSpace l → Ω → ℝ) (s t : ℝ) (h : Height) (ω : Ω) : Height :=
  toHeight (evolve η d v ξ s t h ω)
end

/-- The smoothed height `F_s(H, x) = log ∫ p_s(x - y) e^{H(y)} dy`. -/
def smoothedHeight (s : ℝ) (H : Plane → ℝ) (x : Plane) : ℝ :=
  Real.log (∫ y, heatKernel s (x - y) * Real.exp (H y))

/-! ### Stationary laws -/
section
variable (η : Mollifier) (d v : ℝ)
/-- `μ` is a stationary law of the equation (Sections 1.1 and 2.1) on `𝕋_l` modulo constants. -/
def IsStationaryLaw (l : ℝ≥0∞) (μ : Measure Height) : Prop :=
  IsProbabilityMeasure μ ∧ (∀ᵐ h : Height ∂μ, IsPeriodic l h ∧ cellMean l h = 0) ∧
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
  ∀ H₀ : Ω → Height, Measurable H₀ → P.map H₀ = μ →
    Indep (MeasurableSpace.comap H₀ inferInstance) (noiseSigma ξ (Set.Ici 0 ×ˢ Set.univ)) P →
  ∀ t : ℝ, 0 < t → P.map (fun ω => center l (flow η d v ξ 0 t (H₀ ω) ω)) = μ
end

/-! ### The maximiser and conditional variances -/
section
variable (η : Mollifier) (d v : ℝ) {l : ℝ≥0∞} {Ω : Type*} [MeasurableSpace Ω]
/-- The density `m_s` of Section 1.3, centred at `x` and lifted to the plane: the measure with density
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

/-! ### The measurements of Definition 1.1 -/
section
/-- `K_t(y) = ∫_0^t (ρ_d ∗ p^l_{2(1+r)})(y) dr`, with the heat kernel periodised over the torus. In units
of `R`, `K_1(0) = ∫_1^2 (ρ_d ∗ p_{2s})(0) ds` is the denominator of the variance `V_R` of Definition 1.1:
its value for the linear equation of strength one. -/
def linearSmoothedCovariance (η : Mollifier) (d : ℝ) (l : ℝ≥0∞) (t : ℝ) (y : Plane) : ℝ :=
  ∫ r in (0 : ℝ)..t, ∫ z,
    rescale d η.autocorr z * periodize l (heatKernel (2 * (1 + r))) (y - z)

/-- The effective diffusivity `N_R = (log 2)⁻¹ ∫_1^2 E[∫ |y|²/(2s) m_s(y) dy] ds/s` of Definition 1.1, in units
of `R`, for an initial height of law `μ`, with the density `m_s` at the origin lifted to the plane. -/
def spread (μ : Measure Height) : ℝ :=
  (Real.log 2)⁻¹ * ∫ s in (1 : ℝ)..2,
    (∫ h, ∫ y, ‖y‖ ^ 2 / (2 * s) ∂maximiser s h 0 ∂μ) / s

variable {l : ℝ≥0∞} {Ω : Type*} [MeasurableSpace Ω]
/-- The variance `V_R = E[Var[F_1(H_1, 0) | H_0]] / K_1(0)` of Definition 1.1, in units of `R`: the
conditional variance over the noise, at a fixed initial height `h`, averaged over `h` of law `μ`. -/
def pointVariance (η : Mollifier) (d v : ℝ) (μ : Measure Height) (P : Measure Ω)
    (ξ : NoiseSpace l → Ω → ℝ) : ℝ :=
  (linearSmoothedCovariance η d l 1 0)⁻¹ *
    ∫ h, condVariance η d v P ξ 1 (fun h => smoothedHeight 1 h 0) h ∂μ

/-- The effective noise `Q_R = (L/R)² E[Var[⟨F_1(H_1, ·)⟩ | H_0]]` of Definition 1.1, in units of `R`
(`L/R = l`): the spatial average is taken before the conditional variance. -/
def measuredNoise (η : Mollifier) (d v : ℝ) (μ : Measure Height) (P : Measure Ω)
    (ξ : NoiseSpace l → Ω → ℝ) : ℝ :=
  l.toReal ^ 2 * ∫ h, condVariance η d v P ξ 1 (fun h => cellMean l (smoothedHeight 1 h)) h ∂μ

/-- The effective coupling `g_R = Q_R / N_R³` of Definition 1.1. -/
def measuredCoupling (η : Mollifier) (d v : ℝ) (μ : Measure Height) (P : Measure Ω)
    (ξ : NoiseSpace l → Ω → ℝ) : ℝ :=
  measuredNoise η d v μ P ξ / spread μ ^ 3
end

/-- The running coupling `u_R` of Section 1.3 by its formula `1/u_R = 1/u_ε - (2π)⁻¹ log(R/ε)`, with
`u_ε = cutoffCoupling η v`. The paper uses `u_R` only where the right side is positive; the
hypothesis `0 < u_R` of the theorems includes this (Lean's `x⁻¹` is positive iff `x` is). -/
def runningCoupling (η : Mollifier) (v ε R : ℝ) : ℝ :=
  (1 / cutoffCoupling η v - (2 * Real.pi)⁻¹ * Real.log (R / ε))⁻¹

/-! ### The measurements of Section 3.2, read from the dynamics -/
section
/-- The curvature test function `f = -Δρ_{1/4}` of Section 3.2. -/
def curvatureFunction (η : Mollifier) : Plane → ℝ :=
  fun x => -Δ (rescale (1 / 4) η.autocorr) x

/-- The slope test function `∂_i(ρ_d ∗ f)` of Section 3.2; the coordinates `0, 1` are the paper's
`1, 2`. -/
def slopeFunction (η : Mollifier) (d : ℝ) (i : Fin 2) : Plane → ℝ :=
  fun x => gradient (rescale d η.autocorr ⋆ curvatureFunction η) x i

/-- The functional `H ↦ ∫ (h / p^l_1) m_1` of a height, for an `l`-periodic numerator `h`, with the
periodised heat kernel `p^l_1` and the density `m_1` at the origin lifted to the plane. -/
def normalizedHeightTest (l : ℝ≥0∞) (h : Plane → ℝ) (H : Height) : ℝ :=
  ∫ x, h x / periodize l (heatKernel 1) x ∂maximiser 1 H 0

/-- The test `X_i(H) = ∫ ∂_i(ρ_d ∗ f) e^{H - F_1(H,0)}` of Section 3.2, on the torus: the periodised
numerator against `m_1 = p_1 e^{H - F_1(H,0)}`, divided by the periodised `p_1`. -/
def slopeTest (η : Mollifier) (d : ℝ) (l : ℝ≥0∞) (i : Fin 2) : Height → ℝ :=
  normalizedHeightTest l (periodize l (slopeFunction η d i))

/-- The test `Y(H) = ∫ f e^{H - F_1(H,0)}` of Section 3.2, on the torus, written as `slopeTest`. -/
def curvatureTest (η : Mollifier) (l : ℝ≥0∞) : Height → ℝ :=
  normalizedHeightTest l (periodize l (curvatureFunction η))

/-- The real Fourier transform `ĥ(k) = ∫ h(x) cos(k·x) dx` of an even function. -/
def cosineTransform (h : Plane → ℝ) (k : Plane) : ℝ :=
  ∫ x, h x * Real.cos ⟪k, x⟫_ℝ

/-- The angular frequency `(2π/l) m` of the integer mode `m`. -/
def angularFrequency (l : ℝ≥0∞) (m : Fin 2 → ℤ) : Plane :=
  (2 * Real.pi / l.toReal) • WithLp.toLp 2 (fun i => (m i : ℝ))

/-- The covariance `𝒞(t) = l⁻² Σ_k k₁² |k|² ρ̂_d(k)³ ρ̂_{1/4}(k)² e^{-|k|² t/2}` of the linear test
(Section 7.2), over the frequencies `k = (2π/l) m`, with `ρ̂_d(k) = η̂(dk)²` and
`ρ̂_{1/4}(k) = η̂_{1/4}(k)²`. -/
def linearCovariance (η : Mollifier) (d : ℝ) (l : ℝ≥0∞) (t : ℝ) : ℝ :=
  (l.toReal ^ 2)⁻¹ * ∑' m : Fin 2 → ℤ,
    (angularFrequency l m 0 ^ 2 * ‖angularFrequency l m‖ ^ 2 *
      cosineTransform η (d • angularFrequency l m) ^ 6 *
      cosineTransform (rescale (1 / 4) η) (angularFrequency l m) ^ 4 *
      Real.exp (-‖angularFrequency l m‖ ^ 2 * t / 2))

/-- The ratio `𝓡(N) = 2(1 - 𝒞(Nτ)/𝒞(0))` of Section 3.2: the paper defines `𝓡(N)` as a ratio of two
expectations for the linear equation with diffusivity `N`, and Lemma 7.3 computes it to be this
number. -/
def rateFunction (η : Mollifier) (d : ℝ) (l : ℝ≥0∞) (τ N : ℝ) : ℝ :=
  2 * (1 - linearCovariance η d l (N * τ) / linearCovariance η d l 0)

variable {l : ℝ≥0∞} {Ω : Type*} [MeasurableSpace Ω]
/-- The mean square change `E[(V(H_τ) - V(H_0))²]` of a function `V` of the height over the time
`τ`, for an initial height of law `μ` and the noise `ξ` under `P`. -/
def meanSquareChange (η : Mollifier) (d v τ : ℝ) (μ : Measure Height) (P : Measure Ω)
    (ξ : NoiseSpace l → Ω → ℝ) (V : Height → ℝ) : ℝ :=
  ∫ h, ∫ ω, (V (flow η d v ξ 0 τ h ω) - V h) ^ 2 ∂P ∂μ

/-- The asymmetry `𝒜 = Σ_i E[X_i(H_0)² Y(H_τ) - X_i(H_τ)² Y(H_0)]` of Section 3.2. -/
def asymmetry (η : Mollifier) (d v τ : ℝ) (μ : Measure Height) (P : Measure Ω)
    (ξ : NoiseSpace l → Ω → ℝ) : ℝ :=
  ∑ i : Fin 2, ∫ h, ∫ ω,
    (slopeTest η d l i h ^ 2 * curvatureTest η l (flow η d v ξ 0 τ h ω) -
      slopeTest η d l i (flow η d v ξ 0 τ h ω) ^ 2 * curvatureTest η l h) ∂P ∂μ

/-- The effective noise `Q̃_R = v E[(X_1(H_τ) - X_1(H_0))²] / (the numerator of 𝓡(1))` of Section 3.2,
with the numerator `2v(𝒞(0) - 𝒞(τ))` (Lemma 7.3). -/
def dynamicNoise (η : Mollifier) (d v τ : ℝ) (μ : Measure Height) (P : Measure Ω)
    (ξ : NoiseSpace l → Ω → ℝ) : ℝ :=
  v * meanSquareChange η d v τ μ P ξ (slopeTest η d l 0) /
    (2 * v * (linearCovariance η d l 0 - linearCovariance η d l τ))

/-- `N` is a positive solution of `𝓡(N) = E[(X_1(H_τ) - X_1(H_0))²] / Var[X_1(H_0)]`, the equation
that defines the effective diffusivity `Ñ_R` in Section 3.2. -/
def IsDynamicRate (η : Mollifier) (d v τ : ℝ) (μ : Measure Height) (P : Measure Ω)
    (ξ : NoiseSpace l → Ω → ℝ) (N : ℝ) : Prop :=
  0 < N ∧ rateFunction η d l τ N =
    meanSquareChange η d v τ μ P ξ (slopeTest η d l 0) / variance (slopeTest η d l 0) μ

/-- `s` is the limit `s(ε, L) = lim_{v → 0} 𝒜/v²` of Section 3.2 (at cutoff `d` and side `l`), along
every family `μ(v)` of stationary laws. -/
def IsAsymmetryLimit (η : Mollifier) (d τ : ℝ) (P : Measure Ω)
    (ξ : NoiseSpace l → Ω → ℝ) (s : ℝ) : Prop :=
  ∀ μ : ℝ → Measure Height,
    (∀ᶠ v in 𝓝[>] (0 : ℝ), IsStationaryLaw η d v l (μ v)) →
    Tendsto (fun v => asymmetry η d v τ (μ v) P ξ / v ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 s)

/-- The effective nonlinearity `Λ_R = 𝒜 / (s Q̃_R²)` of Section 3.2. -/
def dynamicNonlinearity (η : Mollifier) (d v τ : ℝ) (μ : Measure Height) (P : Measure Ω)
    (ξ : NoiseSpace l → Ω → ℝ) (s : ℝ) : ℝ :=
  asymmetry η d v τ μ P ξ / (s * dynamicNoise η d v τ μ P ξ ^ 2)

/-- The second effective coupling `g̃_R = Λ_R² Q̃_R / Ñ_R³` of Section 3.2, at the rate `N`. -/
def dynamicCoupling (η : Mollifier) (d v τ : ℝ) (μ : Measure Height) (P : Measure Ω)
    (ξ : NoiseSpace l → Ω → ℝ) (s N : ℝ) : ℝ :=
  dynamicNonlinearity η d v τ μ P ξ s ^ 2 * dynamicNoise η d v τ μ P ξ / N ^ 3
end

/-- `s(d, l)` is the limit of `𝒜/v²` at the time `τ` and lies in `[c, C]`, for all cutoffs
`0 < d ≤ 1`, all sides `1 ≤ l < ∞` and every regular white noise. -/
def HasUniformAsymmetryLimit (η : Mollifier) (τ c C : ℝ) (s : ℝ → ℝ≥0∞ → ℝ) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (l : ℝ≥0∞) (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
    1 ≤ l → l < ⊤ → ∀ d ∈ Set.Ioc (0 : ℝ) 1,
      IsAsymmetryLimit η d τ P ξ (s d l) ∧ c ≤ s d l ∧ s d l ≤ C

/-! ### Theorems A and B -/
/-- **Theorem A** of paper 1, "The flow at weak coupling" (Section 1.3). There are `u⋆, θ ∈ (0, 1)` and
`C < ∞`, depending only on `ρ`, with the following properties for all `v > 0` and `0 < ε ≤ R ≤ L` such
that `0 < u_R ≤ u⋆`.
(i) The measurements: `|N_R - 1| ≤ C u_R`, `|V_R - u_R| ≤ C u_R²`, `|Q_R - u_R| ≤ C u_R²`.
(ii) The coupling: `|1/g_R - (1/v - (2π)⁻¹ log(R/ε))| ≤ C`.
(iii) The flow: let `R_k = 2^k ε`. For all `0 ≤ i < j` with `R_j ≤ R`,
`∑_{k=i}^{j-1} |1/g_{R_{k+1}} - 1/g_{R_k} + log 2/(2π)| ≤ C (g_{R_j} + (ε/R_i)^θ + (R_j/L)^θ)`.

How the statement reads the paper.
* `ρ = η ∗ η`: the constants depend on the mollifier `η` (`∀ η ∃ u⋆ θ C`).
* `u_R` is `runningCoupling η v ε R`; the hypothesis `0 < u_R` includes the positivity of the right
  side of its formula, as in the paper.
* The measurements at the radius `R` are computed in units of `R`: those of every stationary law `μ`
  with cutoff `ε/R` on the torus of side `L/R`, for every regular white noise on that torus, on any
  probability space `(Ω, P)`. The paper's measurements in physical units reduce to these by the
  parabolic scaling of the equation (Section 1.1).
* In (iii) the measurements at the radii `R_k`, `i ≤ k ≤ j`, are those of arbitrary stationary laws
  `μ k` and noises `ξ k` at these radii.
* An added conclusion: `g_R > 0` (its inverse occurs in (ii) and (iii)). -/
def TheoremA.Stmt : Prop :=
  ∀ η : Mollifier, ∃ uStar θ C : ℝ, 0 < uStar ∧ uStar < 1 ∧ 0 < θ ∧ θ < 1 ∧ 0 ≤ C ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (v ε R L : ℝ), 0 < v → 0 < ε → ε ≤ R → R ≤ L →
      0 < runningCoupling η v ε R → runningCoupling η v ε R ≤ uStar →
      (∀ μ : Measure Height, IsStationaryLaw η (ε / R) v (ENNReal.ofReal (L / R)) μ →
        ∀ ξ : NoiseSpace (ENNReal.ofReal (L / R)) → Ω → ℝ,
          IsRegularWhiteNoise (ENNReal.ofReal (L / R)) ξ P →
          let u := runningCoupling η v ε R
          let g := measuredCoupling η (ε / R) v μ P ξ
          0 < g ∧
          |spread μ - 1| ≤ C * u ∧
          |pointVariance η (ε / R) v μ P ξ - u| ≤ C * u ^ 2 ∧
          |measuredNoise η (ε / R) v μ P ξ - u| ≤ C * u ^ 2 ∧
          |g⁻¹ - (v⁻¹ - (2 * Real.pi)⁻¹ * Real.log (R / ε))| ≤ C) ∧
      ∀ i j : ℕ, i < j →
        let Rk := fun k : ℕ => ε * 2 ^ k
        Rk j ≤ R →
        ∀ μ : ℕ → Measure Height,
          (∀ k ∈ Finset.Icc i j,
            IsStationaryLaw η (ε / Rk k) v (ENNReal.ofReal (L / Rk k)) (μ k)) →
        ∀ ξ : (k : ℕ) → NoiseSpace (ENNReal.ofReal (L / Rk k)) → Ω → ℝ,
          (∀ k ∈ Finset.Icc i j, IsRegularWhiteNoise (ENNReal.ofReal (L / Rk k)) (ξ k) P) →
          let g := fun k => measuredCoupling η (ε / Rk k) v (μ k) P (ξ k)
          (∑ k ∈ Finset.Ico i j, |(g (k + 1))⁻¹ - (g k)⁻¹ + Real.log 2 / (2 * Real.pi)|) ≤
            C * (g j + (ε / Rk i) ^ θ + (Rk j / L) ^ θ)

/-- **Theorem B** of paper 1, "The flow read from the dynamics" (Section 3.2). There is a time
`τ ∈ (0, 1]`, depending only on `ρ`, with the following properties. The number `s(ε, L)` exists and
lies between two positive constants, uniformly in `ε ≤ 1 ≤ L`. For all `v > 0` and `0 < ε ≤ R ≤ L`
with `0 < u_R ≤ u⋆`, there is exactly one number `Ñ_R > 0` that satisfies the equation of Section 3.2,
and `|Q̃_R - u_R| ≤ C u_R²`, `|Ñ_R - 1| ≤ C u_R`, `|Λ_R - 1| ≤ C u_R`. Moreover, the coupling `g̃_R`
satisfies the flow bound (iii) of Theorem A in place of `g_R`. Here `u⋆, θ` and `C` are as in Theorem A,
possibly with other values, which depend only on `ρ`.

How the statement reads the paper.
* `ρ = η ∗ η`: `τ`, the bounds `c₁, C₁` on `s`, and `u⋆, θ, C` depend on the mollifier `η`.
* As in Theorem A, `u_R` is `runningCoupling η v ε R`, and the measurements at the radius `R` are in
  units of `R` (Section 3.2: "the time `τ` below stands for the time `τR²`, and the number `s(ε, L)`
  below is used as `s(ε/R, L/R)`"): those of every stationary law `μ` with cutoff `ε/R` on the torus
  of side `L/R`, and every regular white noise `ξ` on that torus, at the time `τ`, with
  `s(ε/R, L/R)`.
* `s(ε, L)` is a function `s` of `(d, l) = (ε, L)` that is the limit of `𝒜/v²` as `v → 0`, for every
  noise (`HasUniformAsymmetryLimit`).
* In the flow the measurements at the radii `R_k`, `i ≤ k ≤ j`, are those of arbitrary stationary
  laws `μ k` and noises `ξ k` at these radii, and `Ñ_{R_k}` is any solution `N k` of the equation of
  Section 3.2 (it is unique by the first part).
* An added conclusion: `g̃_R > 0` (its inverse occurs in the flow). -/
def TheoremB.Stmt : Prop :=
  ∀ η : Mollifier, ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧
    ∃ (s : ℝ → ℝ≥0∞ → ℝ) (c₁ C₁ : ℝ), 0 < c₁ ∧ c₁ ≤ C₁ ∧ HasUniformAsymmetryLimit η τ c₁ C₁ s ∧
    ∃ uStar θ C : ℝ, 0 < uStar ∧ uStar < 1 ∧ 0 < θ ∧ θ < 1 ∧ 0 ≤ C ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (v ε R L : ℝ), 0 < v → 0 < ε → ε ≤ R → R ≤ L →
      0 < runningCoupling η v ε R → runningCoupling η v ε R ≤ uStar →
      (∀ μ : Measure Height, IsStationaryLaw η (ε / R) v (ENNReal.ofReal (L / R)) μ →
        ∀ ξ : NoiseSpace (ENNReal.ofReal (L / R)) → Ω → ℝ,
          IsRegularWhiteNoise (ENNReal.ofReal (L / R)) ξ P →
          let u := runningCoupling η v ε R
          (∃! N, IsDynamicRate η (ε / R) v τ μ P ξ N) ∧
          ∀ N : ℝ, IsDynamicRate η (ε / R) v τ μ P ξ N →
            0 < dynamicCoupling η (ε / R) v τ μ P ξ (s (ε / R) (ENNReal.ofReal (L / R))) N ∧
            |dynamicNoise η (ε / R) v τ μ P ξ - u| ≤ C * u ^ 2 ∧
            |N - 1| ≤ C * u ∧
            |dynamicNonlinearity η (ε / R) v τ μ P ξ (s (ε / R) (ENNReal.ofReal (L / R))) - 1| ≤
              C * u) ∧
      ∀ i j : ℕ, i < j →
        let Rk := fun k : ℕ => ε * 2 ^ k
        Rk j ≤ R →
        ∀ μ : ℕ → Measure Height,
          (∀ k ∈ Finset.Icc i j,
            IsStationaryLaw η (ε / Rk k) v (ENNReal.ofReal (L / Rk k)) (μ k)) →
        ∀ ξ : (k : ℕ) → NoiseSpace (ENNReal.ofReal (L / Rk k)) → Ω → ℝ,
          (∀ k ∈ Finset.Icc i j, IsRegularWhiteNoise (ENNReal.ofReal (L / Rk k)) (ξ k) P) →
        ∀ N : ℕ → ℝ, (∀ k ∈ Finset.Icc i j, IsDynamicRate η (ε / Rk k) v τ (μ k) P (ξ k) (N k)) →
          let g := fun k => dynamicCoupling η (ε / Rk k) v τ (μ k) P (ξ k)
            (s (ε / Rk k) (ENNReal.ofReal (L / Rk k))) (N k)
          (∑ k ∈ Finset.Ico i j, |(g (k + 1))⁻¹ - (g k)⁻¹ + Real.log 2 / (2 * Real.pi)|) ≤
            C * (g j + (ε / Rk i) ^ θ + (Rk j / L) ^ θ)

/-- **Theorem A** of paper 1: the measurements, the coupling and its flow at weak coupling. -/
theorem theoremA : TheoremA.Stmt := by
  sorry

/-- **Theorem B** of paper 1: the coupling read from the dynamics follows the same flow. -/
theorem theoremB : TheoremB.Stmt := by
  sorry

end KPZChallenges.Weak
