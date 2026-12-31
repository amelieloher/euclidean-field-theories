module

public import Phi44.Defs.S1314.Setup
public import Phi44.Defs.S12.Setup
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Short waves on the tuned tori: Lemma 13.4 (`l.source`), Theorem 13.5 (`t.short`), Corollary 13.6 (`c.allwaves`)

Objects on the tuned torus of depth `M` (setup `D`, `Phi44.Defs.S1314.Setup`): the spins have the law `T.gibbs M`
(`= spinLaw`), the level `j` the law `T.law M j` (`= levelLaw`), the chain is `depthChain`, the
couplings are `g_j = T.coup M j` (`tunedG`). The momentum is `p = 2πk/L` with `k : TorusSite L`, `X = wave k`
with gradient `waveCoeff k`, and `Y_j = wave (foldMomentum k)`. The level `i(p)` (line 2474: the least `i` with `ℓ_i|p| ≥ b⁻¹`) is
`momentumLevel b (momNorm k)`. The responses `Z_R` are any family with `IsResponseFamily`; they are
unique, and the number `A_R` of the family is `𝒜_R(p)` (`KernelTorus.Stmt`). `‖W_R‖² = sqNorm μ (nonlinearResponse μ X (Z R))`.
Norms are compared squared, in `[0, ∞]`.

"`M ≥ M₀(g, j)`" is `∃ M₀, ∀ M ≥ M₀` after `g` and `j`; the hypotheses `1 ≤ M` (where `T` is constrained) and `j ≤ M` (needed to
name the level `j`) are automatic for `M₀ ≥ max(j, 1)`.
-/

@[expose] public section

open MeasureTheory Filter
open scoped Topology ENNReal Matrix

namespace Phi44

/-- **Lemma 13.4** (`l.source`, paper lines 4557–4563, proof 4491–4550, "Prediction beyond the wavelength").

Paper: "On the tuned torus let `p ≠ 0`, `i = i(p)`, `j ≥ i` and `M ≥ M₀(g, j)`. Then
`‖Π_{Y_j}^⊥ E[X | φ_j]‖ ≤ C g_i b^{-(1+κ/2)(j-i)} ‖X‖`."

Lean form. Order: the setup (`κ` included), `∃ C`, `g` small, `∀ j`, `∃ M₀`. `E[X | φ_j]` is `spinsTo` of the chain
of Section 12, the object in the source `𝓕_j` (`ObservationChain.source`), so that Theorem 13.5 reads it directly; it is the
`predict` almost surely (`PredictEqSpinsTo.Stmt`), which (S5) bounds. `Π_{Y_j}^⊥` is `perpPart` in `L²` of the law
of `φ_j`. The proof uses (S5), the Gaussian domination `TorusGaussianDomination.Stmt` (line 4611) and the domain statement
`SpinsToDomain.Stmt`. -/
def PredictionBeyondWavelength.Stmt : Prop :=
  TunedSetup.Eventually fun D => ∃ C > (0 : ℝ), ∀ᶠ g in 𝓝[>] (0 : ℝ), ∀ T : TunedFlow D g, ∀ j : ℕ, ∃ M₀ : ℕ, ∀ M ≥ M₀, 1 ≤ M → ∀ hj : j ≤ M,
    ∀ k : TorusSite (D.side M), k ≠ 0 →
      let i := momentumLevel D.b (momNorm k)
      i ≤ j →
      sqNorm (T.law M j) (perpPart (T.law M j) (wave (foldMomentum k))
          ((depthChain D.b D.Q M (T.lam M) g).spinsTo j hj (wave k))) ≤
        ENNReal.ofReal ((C * T.coup M i * (D.b : ℝ) ^ (-((1 + D.kap / 2) * ((j : ℝ) - i)))) ^ 2 *
          (sqNorm (T.gibbs M) (wave k)).toReal)

/-- **Background** (definitions of Sections 8 and 12): the two encodings of `E[F | φ_m]` on the tuned torus agree almost
surely: `predict` (`E[· | φ_0]`, then the one-step conditional laws) and `spinsTo` of the chain `depthChain`. Both are iterated
conditional expectations along the Markov chain `φ, φ_0, …, φ_M`; stated for square-integrable `F`, almost everywhere in the
law of `φ_m`. -/
def PredictEqSpinsTo.Stmt : Prop :=
  ∀ (b Q M : ℕ) [NeZero b] [NeZero Q] (mass g : ℝ), 0 < g →
    ∀ (F : TorusField (levelSide Q b M 0) → ℂ), MemLp F 2 (spinLaw b Q M mass g) →
    ∀ (m : ℕ) (hm : m ≤ M),
      predict b Q M mass g F m =ᵐ[levelLaw b Q M mass g m] (depthChain b Q M mass g).spinsTo m hm F

/-- **Background: Gaussian domination** (Fröhlich, Simon and Spencer, [FSS]; used in the proof of Lemma 13.4, paper line 4611;
: "`E[e^{⟨f,φ⟩}] ≤ e^{⟨f,(−Δ)^{-1}f⟩/2}` for `∑_x f(x) = 0`". The infrared bound (e.infrared) of Section 9 bounds
second moments only; line 4611 uses this exponential form (for `‖ψ(y)‖_8 ≤ C|x_0|/ℓ_j` and the exponential moments of `ψ(y)`).

Lean form: on the torus of even side `N` (reflection positivity), for every mass and `g > 0`, for `v` with `∑_x v(x) = 0` and
`w` with `−Δw = v` (`w = (−Δ)^{-1}v` up to a constant, which does not change `⟨v, w⟩`), `e^{⟨v,φ⟩}` is integrable for the Gibbs
measure and `𝔼[e^{⟨v,φ⟩}] ≤ e^{⟨v,w⟩/2}`. ADDED hypothesis `N ≥ 4`, automatic on the tuned tori (side `Q b^M` with `Q` even and
`Q ≥ b ≥ 3`); it avoids the degenerate torus of side `2`, where the two neighbours in a direction coincide. -/
def TorusGaussianDomination.Stmt : Prop :=
  ∀ g : ℝ, 0 < g → ∀ (N : ℕ) [NeZero N], Even N → 4 ≤ N → ∀ (mass : ℝ) (v w : TorusField N), ∑ x, v x = 0 →
    (-laplacian N) *ᵥ w = v →
      Integrable (fun φ => Real.exp (v ⬝ᵥ φ)) (torusGibbs N mass g) ∧
      ∫ φ, Real.exp (v ⬝ᵥ φ) ∂torusGibbs N mass g ≤ Real.exp ((v ⬝ᵥ w) / 2)

/-- **Background: the conditional expectations of the spins given `φ_j` are true conditional expectations** (lines 274–284,
396). For `F ∈ L²` of the spins and `j ≤ M`, `E[F | φ_j]` (`spinsTo` of the chain `depthChain`, an iterated
integral along the chain) lies in `L²` of the law of `φ_j`, and at almost every `φ_j` the function `F` is integrable for the
law of the spins given `φ_j` (`spinsLawGiven`) and `E[F | φ_j]` is its integral. Read in Lemma 13.4 (`spinsTo` of the spin
wave) and in Lemma 14.4 (the gradient difference `gradDifference` applies `spinsTo` to `F` and to `B_j∂F`). It follows from
`ChainConsistency.Stmt` and `ChainDomination.Stmt` of Section 12 (the posteriors are probability measures dominated by a finite
multiple of the prior; Fubini for kernels, the tower property and Jensen's inequality). -/
def SpinsToDomain.Stmt : Prop :=
  ∀ (b Q M : ℕ) [NeZero b] [NeZero Q] (mass g : ℝ), 0 < g →
    ∀ (F : TorusField (levelSide Q b M 0) → ℂ), MemLp F 2 (spinLaw b Q M mass g) →
    ∀ (j : ℕ) (hj : j ≤ M),
      MemLp ((depthChain b Q M mass g).spinsTo j hj F) 2 (levelLaw b Q M mass g j) ∧
        ∀ᵐ ψ ∂levelLaw b Q M mass g j,
          Integrable F ((depthChain b Q M mass g).spinsLawGiven j hj ψ) ∧
            (depthChain b Q M mass g).spinsTo j hj F ψ = ∫ φ, F φ ∂(depthChain b Q M mass g).spinsLawGiven j hj ψ

/-- **Theorem 13.5** (`t.short`, paper lines 4628–4634, proof 4560–4584, "All waves").

Paper: "On the tuned torus let `p ≠ 0`, `i = i(p)`, `m ≥ i` and `M ≥ M₀(g, m)`. Then `‖W_{ℓ_m}‖ ≤ C g_i b^{-κ(m-i)/2} ℓ_m`."

Lean form. Order: the setup, then `C` (the response constant, the lag `k` and the amplitude `D` of the induction
are chosen inside the proof before `g` and do not occur), then `g` small, `∀ m`, `∃ M₀`. -/
def ShortWaves.Stmt : Prop :=
  TunedSetup.Eventually fun D => ∃ C > (0 : ℝ), ∀ᶠ g in 𝓝[>] (0 : ℝ), ∀ T : TunedFlow D g, ∀ m : ℕ, ∃ M₀ : ℕ, ∀ M ≥ M₀, 1 ≤ M →
    ∀ k : TorusSite (D.side M), k ≠ 0 →
      let i := momentumLevel D.b (momNorm k)
      i ≤ m →
      ∀ (A : ℝ → ℝ) (Z : ℝ → TorusField (D.side M) → ℂ) (G : ℝ → TorusField (D.side M) → TorusSite (D.side M) → ℂ),
        IsResponseFamily (T.gibbs M) (wave k) (waveCoeff k) A Z G →
        sqNorm (T.gibbs M) (nonlinearResponse (T.gibbs M) (wave k) (Z (D.ell m))) ≤
          ENNReal.ofReal ((C * T.coup M i * (D.b : ℝ) ^ (-(D.kap * ((m : ℝ) - i) / 2)) * D.ell m) ^ 2)

/-- **Corollary 13.6** (`c.allwaves`, paper lines 4662–4669, proof 4595–4597, "The response at every momentum").

Paper: "On the tuned torus, for every momentum, `m ≥ 0`, `ℓ_m ≤ R ≤ ℓ_{m+1}` and `M ≥ M₀(g, m)`, (e.Wall) `‖W_R‖ ≤ C g_m R`."

Lean form. Order: the setup, `∃ C`, `g` small, `∀ m`, `∃ M₀`, then every momentum and `R`. -/
def ResponseAllMomenta.Stmt : Prop :=
  TunedSetup.Eventually fun D => ∃ C > (0 : ℝ), ∀ᶠ g in 𝓝[>] (0 : ℝ), ∀ T : TunedFlow D g, ∀ m : ℕ, ∃ M₀ : ℕ, ∀ M ≥ M₀, 1 ≤ M →
    ∀ (k : TorusSite (D.side M)) (A : ℝ → ℝ) (Z : ℝ → TorusField (D.side M) → ℂ)
      (G : ℝ → TorusField (D.side M) → TorusSite (D.side M) → ℂ),
      IsResponseFamily (T.gibbs M) (wave k) (waveCoeff k) A Z G →
      ∀ R ∈ Set.Icc (D.ell m) (D.ell (m + 1)),
        sqNorm (T.gibbs M) (nonlinearResponse (T.gibbs M) (wave k) (Z R)) ≤
          ENNReal.ofReal ((C * T.coup M m * R) ^ 2)

end Phi44
