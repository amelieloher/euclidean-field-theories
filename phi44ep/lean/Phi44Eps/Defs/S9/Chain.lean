module

public import Phi44Eps.Defs.S5.Volume
public import Phi44Eps.Defs.P1b.Noise
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# The chain of observations: definitions (paper, Section 9.4, lines 2951–3001)

Paper `paper/phi44eps.tex`, e.src.obs (line 2956), e.src.coarse (2968), e.src.sde (2975), the paragraph "Infinite volume" (2999), e.obs (184). Used by Sections 9, 11, 14 to 20.

**The base.** A base is a pair `(R, h)` of a length `R < ∞` and a source `h`, or `(∞, 0)` (line 2954). Lengths of a base are `R : ℝ≥0∞`, as in `S5/Volume` (`cutKernelTop`,
`cutLawTop`, `torusCutLawTop`); the lengths `r` of the observations are real, `0 < r ≤ R`, that is `r ∈ chainLengths R`. `IsChainBase R h` is the condition on a base.

**The chain.** `IsObservations` is e.src.obs on any set `X` of sites, for a field `φ` and observations `H r`, `0 < r ≤ R`, on a probability space `(Ω, P)`:
`φ` has the law `μ`, and `ζ_r = H_r - h - D_{r,R} φ` is a centred Gaussian process with `cov(ζ_r, ζ_{r'}) = D_{max(r,r'),R}`, independent of `φ`. So the joint law of the field and
all observations is determined, and the statements hold for every such chain. `IsTorusChain` and `IsLatticeChain` are the chains of the paper on a torus and on `ℤ³`; the law
`μ` is `E_{R,h}`, and `E` for `R = ∞`. That chains exist for every base is the background statement `Phi44Eps.ObservationChainExists.Stmt`.
* The process `ζ` is part of the definition only through `obsNoise`, so nothing is chosen.
* The paths `r ↦ ζ_r(x)` are almost surely continuous. The paper does not say this at line 2959, but it uses it: the chain solves a stochastic equation (line 2975), and
  `ζ` is a continuous martingale (line 3929). A Gaussian process with this covariance has such a version, so this is the choice of the version and no restriction on the law.
* The maps `φ` and `H r` are measurable, not only almost everywhere, so that the σ-algebra of the observations is a sub-σ-algebra of the one on `Ω`.

**Conditional laws.** `HasConditionalLaw μ Y P m`: given the σ-algebra `m`, the random element `Y` has the law `μ ω`. `IsConditionalChain` is the sentence "given `(h_u)_{r ≤ u ≤ R}`,
the field and the observations at lengths below `r` have the law that belongs to `(r, h_r)`" (line 2964): the field has the law `E_{r,h_r}`, and the finer observations are
`h_s = h_r + D_{s,r} φ + ζ'_s` with a noise `ζ'` that belongs to the length `r` and is independent of the field and of the coarse observations.

**The equation** e.src.sde. The noise is additive and its coefficient `(α d_r K_r)^{1/2}` is a smooth deterministic function, so the equation is an integral equation for every
single path of the Brownian motion (`IsChainPath`), as for the dynamics in `P1b/Langevin`. The stochastic integral of a smooth matrix function `σ` is, by integration by parts,
`∫₀ᵗ σ dw = σ(t) w(t) - σ(0) w(0) - ∫₀ᵗ σ'(s) w(s) ds` (`smoothStochasticIntegral`); this is the Itô integral, for almost every path.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix

namespace Phi44Eps

/-! ### Lengths, bases and the kernels `D_{r,R}` -/

/-- The lengths `0 < r ≤ R` of the observations that belong to a base `(R, h)`, `0 < R ≤ ∞` (line 2957). -/
def chainLengths (R : ℝ≥0∞) : Set ℝ := {r | 0 < r ∧ ENNReal.ofReal r ≤ R}

/-- The lengths `r ≤ u ≤ R`, with `u < ∞` (line 2964). -/
def coarseLengths (r : ℝ) (R : ℝ≥0∞) : Set ℝ := {u | r ≤ u ∧ ENNReal.ofReal u ≤ R}

/-- `(R, h)` is a base: a length `0 < R < ∞` and any source `h`, or `R = ∞` and `h = 0` (line 2954). -/
structure IsChainBase {X : Type*} (R : ℝ≥0∞) (h : X → ℝ) : Prop where
  pos : 0 < R
  source_eq_zero : R = ⊤ → h = 0

/-- The kernel of `D_{r,R} = D_r - D_R` on `ℤ³`, with `D_∞ = 0` (line 2954). -/
def windowKernel (ε r : ℝ) (R : ℝ≥0∞) (x : Site) : ℝ := cutKernel ε r x - cutKernelTop ε R x

/-- The kernel of `D_{r,R} = D_r - D_R` on the torus of side `N`, with `D_∞ = 0` (line 2954). -/
def torusWindowKernel (N : ℕ) [NeZero N] (ε r : ℝ) (R : ℝ≥0∞) (x : TorusSite N) : ℝ :=
  torusCutKernel N ε r x - torusCutKernelTop N ε R x

/-- The matrix of `D_{r,R}` on the torus of side `N`. For `0 < r < R` it is positive definite. -/
def torusWindowMatrix (N : ℕ) [NeZero N] (ε r : ℝ) (R : ℝ≥0∞) : Matrix (TorusSite N) (TorusSite N) ℝ :=
  fun x y => torusWindowKernel N ε r R (x - y)

/-- `Z_R(h) = E[exp(⟨h,φ⟩ - ½⟨φ,D_Rφ⟩)]` on the torus (e.ZR, line 199) for `0 < R ≤ ∞`, where `E` is the law without cutoff and source. For `R < ∞` it is `torusZ` of the core,
and `Z_∞(0) = 1`. -/
def torusZTop (N : ℕ) [NeZero N] (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ) (R : ℝ≥0∞) (h : TorusField N) : ℝ :=
  tiltPartition (torusLaw N ε g lam 0 0) (fun x y => torusCutKernelTop N ε R (x - y)) h

/-- The Gaussian density on `ℝ^X` with the mean `m` and the covariance matrix `S`, which has to be positive definite. -/
def gaussianDensity {X : Type*} [Fintype X] [DecidableEq X] (S : Matrix X X ℝ) (m k : X → ℝ) : ℝ :=
  (√((2 * Real.pi) • S).det)⁻¹ * Real.exp (-((k - m) ⬝ᵥ (S⁻¹ *ᵥ (k - m))) / 2)

/-! ### Gaussian noises, paths -/

section General

variable {X Ω : Type*} [MeasurableSpace Ω]

/-- A process of fields `(H_r)_{r ∈ S}` as one random element of `S → X → ℝ`. -/
def obsPath (H : ℝ → Ω → X → ℝ) (S : Set ℝ) (ω : Ω) : S → X → ℝ := fun r => H r ω

/-- The σ-algebra generated by the fields `H_r`, `r ∈ S`. -/
@[instance_reducible]
def obsSigma (H : ℝ → Ω → X → ℝ) (S : Set ℝ) : MeasurableSpace Ω := MeasurableSpace.comap (obsPath H S) inferInstance

/-- `(ζ_r)_{r ∈ S}` is a centred Gaussian process of fields on `X` with `cov(ζ_r(x), ζ_{r'}(y)) = C r r' x y`, and with almost surely continuous paths `r ↦ ζ_r(x)`, `r ∈ S`. -/
structure IsGaussianNoise (S : Set ℝ) (C : ℝ → ℝ → X → X → ℝ) (ζ : ℝ → Ω → X → ℝ) (P : Measure Ω) : Prop where
  gaussian : IsGaussianProcess (fun (p : S × X) ω => ζ p.1 ω p.2) P
  mean_zero : ∀ r ∈ S, ∀ x, ∫ ω, ζ r ω x ∂P = 0
  covariance : ∀ r ∈ S, ∀ r' ∈ S, ∀ x y, cov[fun ω => ζ r ω x, fun ω => ζ r' ω y; P] = C r r' x y
  continuous : ∀ᵐ ω ∂P, ∀ x, ContinuousOn (fun r => ζ r ω x) S

/-! ### The observations of a field -/

/-- The noise `ζ_r = h_r - k - D_r φ` in observations `h_r = k + D_r φ + ζ_r` (e.src.obs). The base point `k` may be random. On an infinite set the sum over `y` converges
absolutely almost surely, for the kernels and laws of the paper. -/
def obsNoise (D : ℝ → X → X → ℝ) (k : Ω → X → ℝ) (φ : Ω → X → ℝ) (H : ℝ → Ω → X → ℝ) (r : ℝ) (ω : Ω) (x : X) : ℝ :=
  H r ω x - k ω x - ∑' y, D r x y * φ ω y

/-- **The observations that belong to a base** (e.src.obs, line 2956), on any set `X` of sites. `φ` is a random field with the law `μ`, and
`h_r = h + D_{r,R} φ + ζ_r` for `0 < r ≤ R`, where `(ζ_r)` is a centred Gaussian process, independent of `φ`, with `cov(ζ_r, ζ_{r'}) = D_{max(r,r'),R}`. Here `D r x y` is the entry
of `D_{r,R}`. For `R < ∞` the covariance of `ζ_R` is zero, so `h_R = h` almost surely. -/
structure IsObservations (R : ℝ≥0∞) (D : ℝ → X → X → ℝ) (μ : Measure (X → ℝ)) (h : X → ℝ) (φ : Ω → X → ℝ) (H : ℝ → Ω → X → ℝ) (P : Measure Ω) : Prop where
  isProbabilityMeasure : IsProbabilityMeasure P
  measurable_field : Measurable φ
  measurable_obs : ∀ r ∈ chainLengths R, Measurable (H r)
  field_law : P.map φ = μ
  noise : IsGaussianNoise (chainLengths R) (fun r r' => D (max r r')) (obsNoise D (fun _ => h) φ H) P
  indep : IndepFun φ (obsPath (obsNoise D (fun _ => h) φ H) (chainLengths R)) P

/-- Given the σ-algebra `m`, the random element `Y` has the law `μ ω`: `E[F(Y) | m] = ∫ F dμ ω` almost surely, for every measurable `F` for which `F(Y)` is integrable. With
`F = 1` it says that `μ ω` is almost surely a probability measure. -/
def HasConditionalLaw {E : Type*} [MeasurableSpace E] (μ : Ω → Measure E) (Y : Ω → E) (P : Measure Ω) (m : MeasurableSpace Ω) : Prop :=
  ∀ F : E → ℝ, Measurable F → Integrable (fun ω => F (Y ω)) P → P[fun ω => F (Y ω) | m] =ᵐ[P] fun ω => ∫ y, F y ∂μ ω

/-- "Given `(h_u)_{r ≤ u ≤ R}`, the field and the observations at lengths below `r` have the law that belongs to `(r, h_r)`" (Lemma 9.7(i), line 2964). `law k` is the law
`E_{r,k}` and `D s x y` the entry of `D_{s,r}`.
* `field`: given the coarse observations the field has the law `E_{r,h_r}`.
* `noise`, `indep`: `h_s = h_r + D_{s,r} φ + ζ'_s` for `0 < s ≤ r`, where `ζ'` is the noise that belongs to the length `r`, independent of the field and of the coarse
  observations. So, given the coarse observations, `φ` and `(h_s)_{s ≤ r}` are related as in e.src.obs with the base `(r, h_r)`. -/
structure IsConditionalChain (r : ℝ) (R : ℝ≥0∞) (D : ℝ → X → X → ℝ) (law : (X → ℝ) → Measure (X → ℝ)) (φ : Ω → X → ℝ) (H : ℝ → Ω → X → ℝ) (P : Measure Ω) :
    Prop where
  field : HasConditionalLaw (fun ω => law (H r ω)) φ P (obsSigma H (coarseLengths r R))
  noise : IsGaussianNoise (chainLengths (ENNReal.ofReal r)) (fun s s' => D (max s s')) (obsNoise D (H r) φ H) P
  indep : IndepFun (fun ω => (φ ω, obsPath H (coarseLengths r R) ω)) (obsPath (obsNoise D (H r) φ H) (chainLengths (ENNReal.ofReal r))) P

end General

section Chains

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The field `φ` and the observations `H r`, `0 < r ≤ R`, that belong to the base `(R, h)` on the torus of side `N` (e.src.obs, line 2956). The field has the law `E_{R,h}`,
and `E` for the base `(∞, 0)`. -/
abbrev IsTorusChain (N : ℕ) [NeZero N] (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ) (R : ℝ≥0∞) (h : TorusField N) (φ : Ω → TorusField N) (H : ℝ → Ω → TorusField N)
    (P : Measure Ω) : Prop :=
  IsObservations R (fun r => torusWindowMatrix N ε r R) (torusCutLawTop N ε g lam R h) h φ H P

/-- The field `φ` and the observations `H r`, `0 < r ≤ R`, that belong to the base `(R, h)` on `ℤ³` (lines 2999, 3031). For the base `(∞, 0)` these are the observations e.obs
(line 184) of the free state without cutoff; at `lam = criticalMass ε g` they are the observations of the critical field. -/
abbrev IsLatticeChain (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ) (R : ℝ≥0∞) (h : Field) (φ : Ω → Field) (H : ℝ → Ω → Field) (P : Measure Ω) : Prop :=
  IsObservations R (fun r x y => windowKernel ε r R (x - y)) (cutLawTop ε g lam R h) h φ H P

/-- Lemma 9.7(i) on the torus: given `(h_u)_{r ≤ u ≤ R}`, the field and the finer observations belong to `(r, h_r)`. -/
abbrev IsTorusConditionalChain (N : ℕ) [NeZero N] (ε : ℝ) (g : ℝ≥0∞) (lam r : ℝ) (R : ℝ≥0∞) (φ : Ω → TorusField N) (H : ℝ → Ω → TorusField N) (P : Measure Ω) :
    Prop :=
  IsConditionalChain r R (fun s => torusWindowMatrix N ε s (ENNReal.ofReal r)) (torusCutLaw N ε g lam r) φ H P

/-- The same on `ℤ³` (line 2999). -/
abbrev IsLatticeConditionalChain (ε : ℝ) (g : ℝ≥0∞) (lam r : ℝ) (R : ℝ≥0∞) (φ : Ω → Field) (H : ℝ → Ω → Field) (P : Measure Ω) : Prop :=
  IsConditionalChain r R (fun s x y => windowKernel ε s (ENNReal.ofReal r) (x - y)) (cutLaw ε g lam r) φ H P

end Chains

/-! ### One observation as a literal law -/

/-- The centred Gaussian law on `ℝ^X` with the covariance matrix `S`, which has to be positive semidefinite. -/
def centredGaussian {X : Type*} [Fintype X] [DecidableEq X] (S : Matrix X X ℝ) : Measure (X → ℝ) := (multivariateGaussian 0 S).map WithLp.ofLp

/-- The joint law of the field and of one observation `h_r = h + D_{r,R} φ + ζ_r` that belong to `(R, h)` on the torus, for `0 < r ≤ R`: a literal measure on pairs of fields.
Every chain has this law at the length `r`: `Phi44Eps.ObservationPairLaw.Stmt`. -/
def torusObsPairLaw (N : ℕ) [NeZero N] (ε : ℝ) (g : ℝ≥0∞) (lam r : ℝ) (R : ℝ≥0∞) (h : TorusField N) : Measure (TorusField N × TorusField N) :=
  ((torusCutLawTop N ε g lam R h).prod (centredGaussian (torusWindowMatrix N ε r R))).map fun p => (p.1, h + torusWindowMatrix N ε r R *ᵥ p.1 + p.2)

/-- The law of the observation `h_r` that belongs to `(R, h)` on the torus. -/
def torusObsLaw (N : ℕ) [NeZero N] (ε : ℝ) (g : ℝ≥0∞) (lam r : ℝ) (R : ℝ≥0∞) (h : TorusField N) : Measure (TorusField N) :=
  (torusObsPairLaw N ε g lam r R h).map Prod.snd

/-! ### The equation of the chain on a torus -/

/-- The integral `∫₀ᵗ σ(s) dw(s)` of a differentiable matrix function `σ` against a continuous path `w`, by integration by parts. For a Brownian motion it is the stochastic
integral, for almost every path. -/
def smoothStochasticIntegral {X : Type*} [Fintype X] (σ : ℝ → Matrix X X ℝ) (w : X → ℝ≥0 → ℝ) (t : ℝ) (x : X) : ℝ :=
  ∑ y, (σ t x y * w y t.toNNReal - σ 0 x y * w y 0 - ∫ s in (0 : ℝ)..t, deriv (fun s => σ s x y) s * w y s.toNNReal)

section Equation

variable (N : ℕ) [NeZero N] (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ)

/-- The drift `α d_r K_r m_r(k)` of e.src.sde (line 2975) at the length `r` and the source `k`. -/
def chainDrift (r : ℝ) (k : TorusField N) (x : TorusSite N) : ℝ :=
  alphaExp ε * cutMass ε r * ∑ y, torusSmoothingKernel N r (x - y) * fieldMean (torusCutLaw N ε g lam r k) y

/-- The matrix `(α d_r K_r)^{1/2} = (α d_r)^{1/2} e^{r²Δ/2}` at the length `r = R e^{-t}` (line 2975). -/
def chainNoiseMatrix (R t : ℝ) : Matrix (TorusSite N) (TorusSite N) ℝ :=
  fun x y => √(alphaExp ε * cutMass ε (R * Real.exp (-t))) * torusHeatKernel N ((R * Real.exp (-t)) ^ 2 / 2) (x - y)

/-- `U` solves the equation of the chain (e.src.sde, line 2975) from the length `R` down, with the value `k` at `R`, for one path `w` of the Brownian motion. With `r = R e^{-t}`
and `dt = -dr/r` the equation is, for `0 < r ≤ R`,
`U_r = k + ∫_r^R α d_u K_u m_u(U_u) du/u + ∫_0^{log(R/r)} (α d K)^{1/2} dw`. The paths are continuous, so the first integral converges. -/
structure IsChainPath (R : ℝ) (w : TorusSite N → ℝ≥0 → ℝ) (k : TorusField N) (U : ℝ → TorusField N) : Prop where
  continuousOn : ∀ x, ContinuousOn (fun r => U r x) (Set.Ioc 0 R)
  eq : ∀ r ∈ Set.Ioc 0 R, ∀ x,
    U r x = k x + (∫ u in r..R, chainDrift N ε g lam u (U u) x / u) + smoothStochasticIntegral (chainNoiseMatrix N ε R) w (Real.log (R / r)) x

end Equation

/-! ### Checks -/

theorem mem_chainLengths_ofReal {r R : ℝ} (hR : 0 < R) : r ∈ chainLengths (ENNReal.ofReal R) ↔ r ∈ Set.Ioc 0 R := by
  simp [chainLengths, ENNReal.ofReal_le_ofReal_iff hR.le]

theorem mem_chainLengths_top {r : ℝ} : r ∈ chainLengths ⊤ ↔ 0 < r := by
  simp [chainLengths]

/-- For the base `(∞, 0)` the covariance `D_{r,∞}` of the noise is `D_r`, as in e.obs (line 184). -/
theorem windowKernel_top (ε r : ℝ) : windowKernel ε r ⊤ = cutKernel ε r := by
  funext x
  simp [windowKernel, cutKernelTop]

theorem windowKernel_ofReal (ε r : ℝ) {R : ℝ} (hR : 0 < R) (x : Site) : windowKernel ε r (ENNReal.ofReal R) x = cutKernel ε r x - cutKernel ε R x := by
  simp [windowKernel, cutKernelTop, ENNReal.toReal_ofReal hR.le]

theorem torusWindowKernel_ofReal (N : ℕ) [NeZero N] (ε r : ℝ) {R : ℝ} (hR : 0 < R) (x : TorusSite N) :
    torusWindowKernel N ε r (ENNReal.ofReal R) x = torusCutKernel N ε r x - torusCutKernel N ε R x := by
  simp [torusWindowKernel, torusCutKernelTop, ENNReal.toReal_ofReal hR.le]

theorem torusZTop_ofReal (N : ℕ) [NeZero N] (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ) {R : ℝ} (hR : 0 < R) (h : TorusField N) :
    torusZTop N ε g lam (ENNReal.ofReal R) h = torusZ N ε g lam R h := by
  simp [torusZTop, torusZ, torusCutKernelTop, ENNReal.toReal_ofReal hR.le]

/-- The definition as the paper writes it: `h_r = h + D_{r,R} φ + ζ_r`. -/
theorem obs_eq {X Ω : Type*} (D : ℝ → X → X → ℝ) (h : X → ℝ) (φ : Ω → X → ℝ) (H : ℝ → Ω → X → ℝ) (r : ℝ) (ω : Ω) (x : X) :
    H r ω x = h x + ∑' y, D r x y * φ ω y + obsNoise D (fun _ => h) φ H r ω x := by
  simp only [obsNoise]
  ring

/-- The coefficient of the noise in e.src.sde is a smooth function of `t`, so `smoothStochasticIntegral` reads a derivative that exists. -/
theorem differentiable_torusHeatKernel (N : ℕ) [NeZero N] (x : TorusSite N) : Differentiable ℝ fun t => torusHeatKernel N t x := by
  unfold torusHeatKernel torusLaplaceKernel
  fun_prop

end Phi44Eps
