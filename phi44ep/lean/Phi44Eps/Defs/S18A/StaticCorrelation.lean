module

public import Phi44Eps.Defs.S16.Response
public import Phi44Eps.Statements.Foundations.FndB.ForcedEquation

/-!
# Section 18: the diffusion of a block and its static correlation (paper, lines 7567–7596, 7750–7768)

For `0 < r < R` the observation `h_r` has under `𝔼_R` a law on the functions on the torus (line 7571). The diffusion (e.exist.diffusion) is reversible for this law and has the mobility `D_{r,R}`.

* `blockObsLaw`: the law of `h_r` under `𝔼_R`; `blockWindow`: the matrix `D_{r,R}`; `blockRoot`: its positive root.
* `farWave N R` is `v = K_R δ₀`, and `farPrediction` is `f(h) = ⟨v, m_r(h)⟩` (line 7579).
* `IsBlockDiffusion W φ P`: `φ` is the stationary solution of (e.exist.diffusion), driven by the white noise `W`.
* `blockTimeCorr t = 𝔼[f(h(0)) f(h(t))]`, written with the semigroup `e^{t𝓛}` of the form `∫ |B ∂F|² dμ`, `BᵀB = D_{r,R}`, of `P1b/FiniteDiffusion`.
* `staticCorr N ε g lam r K ω = S_{r,K}(ω)` (line 7581), with `R = r e^K`: the Laplace transform of the time correlation, as in the paper.
* `frozenStep`: one step of the recursion (e.exist.chain), as an operator on functions.

**Why this definition of `S_{r,K}`.** The paper defines it by the time correlation of the process. The semigroup gives this number without the choice of a probability space or of a solution. That it is the time correlation of every
solution is `BlockDiffusionFacts.partProcess.Stmt`; that it is `⟨f, ω(ω - 𝓛)⁻¹ f⟩/⟨f, f⟩`, with the spectral measure of e.exist.slope, is asserted in `BlockDiffusionFacts.partSpectral.Stmt` and `.partResolvent.Stmt`.

The definitions read `N`, `ε`, `g`, `λ`, `r`, `R` and not `s₀`: "It is determined by the laws `𝔼_R` and `𝔼_{r,h}`. The dynamics of the spins does not enter, and neither does `s₀`" (line 7583). They have the paper's meaning for
`0 < r < R` and `b = -λ > 0` in the Ising model.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix MatrixOrder InnerProductSpace Matrix.Norms.L2Operator

namespace Phi44Eps

variable (N : ℕ) [NeZero N] (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ)

/-! ### The law, the mobility and the observable -/

/-- The law of the observation `h_r` under `𝔼_R` on the torus of side `N`, `0 < r < R` (line 7571). -/
def blockObsLaw (r R : ℝ) : Measure (TorusField N) := torusObsLaw N ε g lam r (ENNReal.ofReal R) 0

/-- The mobility `D_{r,R} = D_r - D_R` of the block. For `0 < r < R` it is positive definite. -/
def blockWindow (r R : ℝ) : Matrix (TorusSite N) (TorusSite N) ℝ := torusWindowMatrix N ε r (ENNReal.ofReal R)

/-- The positive root `D_{r,R}^{1/2}`. -/
def blockRoot (r R : ℝ) : Matrix (TorusSite N) (TorusSite N) ℝ := CFC.sqrt (blockWindow N ε r R)

/-- `v = K_R δ₀`, the heat kernel at the length `R` (line 7579). -/
def farWave (R : ℝ) : TorusField N := torusSmoothingKernel N R

/-- `f(h) = ⟨v, m_r(h)⟩` with `v = K_R δ₀` (line 7579): the mean of `⟨v,φ⟩` under `𝔼_{r,h}`. -/
def farPrediction (r R : ℝ) (h : TorusField N) : ℝ := farWave N R ⬝ᵥ fieldMean (torusCutLaw N ε g lam r h)

/-! ### The diffusion -/

/-- The drift `-h + D_{r,R} m_r(h)` of (e.exist.diffusion), line 7575. -/
def blockDrift (r R : ℝ) (h : TorusField N) : TorusField N := -h + blockWindow N ε r R *ᵥ fieldMean (torusCutLaw N ε g lam r h)

/-- `φ` is the stationary diffusion (e.exist.diffusion), line 7575: `dh = (-h + D_{r,R} m_r(h)) dt + (2D_{r,R})^{1/2} dB`, where `B` is the white noise `W`, and `h(0)` has the law of `h_r` under `𝔼_R` and is independent of
`W`. The noise is additive, so the equation is an integral equation for every path (`IsForcedPath`). -/
structure IsBlockDiffusion {Ω : Type*} [MeasurableSpace Ω] (r R : ℝ) (W : TorusSite N → ℝ≥0 → Ω → ℝ) (φ : ℝ≥0 → Ω → TorusField N) (P : Measure Ω) : Prop where
  data : IsNoiseWithInitialField (blockObsLaw N ε g lam r R) W (φ 0) P
  solution : ∀ᵐ ω ∂P, IsForcedPath (fun _ => blockDrift N ε g lam r R) (fun t => √2 • (blockRoot N ε r R *ᵥ fun y => W y t ω)) fun t => φ t ω

/-! ### The static correlation -/

/-- The class of `f` in `L²` of the law of `h_r`. -/
def farClass (r R : ℝ) : Lp ℝ 2 (blockObsLaw N ε g lam r R) := toL2 _ (farPrediction N ε g lam r R)

/-- `𝔼[f(h(0)) f(h(t))] = ⟨f, e^{t𝓛} f⟩` for the diffusion of the block, `t ≥ 0`. -/
def blockTimeCorr (r R t : ℝ) : ℝ :=
  ⟪farClass N ε g lam r R, diffusionSemigroup (blockRoot N ε r R) (blockObsLaw N ε g lam r R) t (farClass N ε g lam r R)⟫_ℝ

/-- **The static correlation** `S_{r,K}(ω) = ∫₀^∞ ω e^{-ωt} 𝔼[f(h(0)) f(h(t))]/𝔼[f(h(0))²] dt` of the block from `r` to `R = r e^K` at the rate `ω > 0` (line 7581). -/
def staticCorr (r K ω : ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), ω * Real.exp (-ω * t) *
    (blockTimeCorr N ε g lam r (r * Real.exp K) t / ∫ h, farPrediction N ε g lam r (r * Real.exp K) h ^ 2 ∂blockObsLaw N ε g lam r (r * Real.exp K))

/-! ### Discrete time -/

/-- One step of the recursion (e.exist.chain), line 7753, as an operator on functions: `F ↦ 𝔼[F(h^{(j+1)}) | h^{(j)} = h]`, where
`h^{(j+1)} = e^{-σ} h^{(j)} + (1 - e^{-σ}) D_{r,R} m_r(h^{(j)}) + (1 - e^{-2σ})^{1/2} ξ_j` and `ξ_j` is Gaussian with the covariance `D_{r,R}`, independent of `h^{(j)}`. -/
def frozenStep (r R σ : ℝ) (F : TorusField N → ℝ) (h : TorusField N) : ℝ :=
  ∫ z, F (Real.exp (-σ) • h + (1 - Real.exp (-σ)) • (blockWindow N ε r R *ᵥ fieldMean (torusCutLaw N ε g lam r h)) + √(1 - Real.exp (-2 * σ)) • z)
    ∂centredGaussian (blockWindow N ε r R)

/-- `𝔼[f(h^{(0)}) f(h^{(j)})]` for the recursion (e.exist.chain) that starts from the law of `h_r` under `𝔼_R`: since the recursion is a Markov chain it is `∫ f · T^j f`, with the step `T = frozenStep`. -/
def frozenCorr (r R σ : ℝ) (j : ℕ) : ℝ :=
  ∫ h, farPrediction N ε g lam r R h * ((frozenStep N ε g lam r R σ)^[j] (farPrediction N ε g lam r R)) h ∂blockObsLaw N ε g lam r R

/-! ### Checks -/

/-- `𝔼[f(h^{(0)})²]` is the correlation at `j = 0`. -/
theorem frozenCorr_zero (r R σ : ℝ) :
    frozenCorr N ε g lam r R σ 0 = ∫ h, farPrediction N ε g lam r R h ^ 2 ∂blockObsLaw N ε g lam r R := by
  simp [frozenCorr, sq]

/-- `B² = D_{r,R}` for the root `B`, so `∫ |B ∂F|²` is the form `𝒬(F) = 𝔼_R[⟨∂F(h_r), D_{r,R} ∂F(h_r)⟩]` of line 7587. -/
theorem blockRoot_mul_self {r R : ℝ} (h : (blockWindow N ε r R).PosSemidef) : blockRoot N ε r R * blockRoot N ε r R = blockWindow N ε r R :=
  CFC.sqrt_mul_sqrt_self _ h.nonneg

end Phi44Eps
