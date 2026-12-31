module

public import Phi44Eps.Defs.S9.Chain

/-!
# The chain of observations: Lemma 9.7 and the facts around it

Paper `paper/phi44eps.tex`, `l.src.chain` (line 2961) with its proof (2981–2997), and the paragraph "Infinite volume" (2999).

Lemma 9.7 is split into its three parts, because they are used separately. They are exact statements on every torus, for every mass and for `0 < g ≤ ∞`
(line 2952). The range `0 ≤ ε ≤ 1/5` is that of Section 5 (line 737), whose lemmas on ferromagnets the proof uses; Section 9 has `α ≤ 31/20`, that is `ε ≤ 1/10` (line 2726).

Every part speaks of an arbitrary chain on an arbitrary probability space. `ObservationChainExists.Stmt` says that there are such chains, so nothing here is vacuous.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix

namespace Phi44Eps

/-! ### Lemma 9.7 -/

/-- **Lemma 9.7(i), The chain of observations** (`l.src.chain`, line 2961). Paper: "Consider the field and the observations (e.src.obs) that belong to `(R,h)` on a torus, and let
`0 < r < R`. (i) Given `(h_u)_{r ≤ u ≤ R}`, the field and the observations at lengths below `r` have the law that belongs to `(r,h_r)`. The density of `h_r` is `Z_r/Z_R(h)` times
the Gaussian density with mean `h` and covariance `D_{r,R}`."

Form: the first sentence is `IsTorusConditionalChain`. For the density the matrix `D_{r,R}` is positive definite and `Z_R(h) > 0`, both asserted, so that the inverse, the determinant
and the quotient are the paper's; `Z_∞(0) = 1`. -/
def ObservationChain.partConditionalLaw.Stmt : Prop :=
  ∀ (N : ℕ) [NeZero N] (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ) (R : ℝ≥0∞) (h : TorusField N), 0 ≤ ε → ε ≤ 1 / 5 → IsFerroParam g (-lam) → IsChainBase R h →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (φ : Ω → TorusField N) (H : ℝ → Ω → TorusField N), IsTorusChain N ε g lam R h φ H P →
    ∀ r : ℝ, 0 < r → ENNReal.ofReal r < R →
      IsTorusConditionalChain N ε g lam r R φ H P ∧
      (torusWindowMatrix N ε r R).PosDef ∧ 0 < torusZTop N ε g lam R h ∧
      P.map (H r) = volume.withDensity fun k =>
        ENNReal.ofReal (torusZ N ε g lam r k / torusZTop N ε g lam R h * gaussianDensity (torusWindowMatrix N ε r R) h k)

/-- The noise `ζ_{u|r} = h_u - h - D_{u,R} D_{r,R}⁻¹ (h_r - h)` of the coarse observations given `h_r` (e.src.coarse, line 2968). -/
def coarseNoise (N : ℕ) [NeZero N] (ε r : ℝ) (R : ℝ≥0∞) (h : TorusField N) {Ω : Type*} (H : ℝ → Ω → TorusField N) (u : ℝ) (ω : Ω) : TorusField N :=
  H u ω - h - (torusWindowMatrix N ε u R * (torusWindowMatrix N ε r R)⁻¹) *ᵥ (H r ω - h)

/-- **Lemma 9.7(ii), The chain of observations** (`l.src.chain`, e.src.coarse, line 2966). Paper: "For `r ≤ u ≤ R`, `h_u = h + D_{u,R} D_{r,R}⁻¹ (h_r - h) + ζ_{u|r}`, where
`(ζ_{u|r})_u` is a centred Gaussian process that is independent of `φ` and of the observations at lengths up to `r`."

Form: the equation is the definition of `coarseNoise`. The covariance `D_{max(u,u'),R} - D_{u,R} D_{r,R}⁻¹ D_{u',R}` of the process, which the paper computes only for `u = u'`
(e.obs.backward, lines 5993–5995), is stated too; it follows from the equation and e.src.obs. The matrix `D_{r,R}` is positive definite, so its inverse is the paper's. -/
def ObservationChain.partCoarse.Stmt : Prop :=
  ∀ (N : ℕ) [NeZero N] (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ) (R : ℝ≥0∞) (h : TorusField N), 0 ≤ ε → ε ≤ 1 / 5 → IsFerroParam g (-lam) → IsChainBase R h →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (φ : Ω → TorusField N) (H : ℝ → Ω → TorusField N), IsTorusChain N ε g lam R h φ H P →
    ∀ r : ℝ, 0 < r → ENNReal.ofReal r < R →
      (torusWindowMatrix N ε r R).PosDef ∧
      IsGaussianNoise (coarseLengths r R)
        (fun u u' => torusWindowMatrix N ε (max u u') R - torusWindowMatrix N ε u R * (torusWindowMatrix N ε r R)⁻¹ * torusWindowMatrix N ε u' R)
        (coarseNoise N ε r R h H) P ∧
      IndepFun (fun ω => (φ ω, obsPath H (Set.Ioc 0 r) ω)) (obsPath (coarseNoise N ε r R h H) (coarseLengths r R)) P

/-- **Lemma 9.7(iii), The equation of the chain** (`l.src.chain`, e.src.sde, line 2972). Paper: "Let `R < ∞`. With `r = Re^{-t}` the process `t ↦ h_r` is the solution of
`dh_r = α d_r K_r m_r(h_r) dt + (α d_r K_r)^{1/2} dB_t`, `h_R = h`, where `B` is a Brownian motion with values in `ℝ^{𝕋_n}`", and line 2997: "By construction the increments of
`B` after the time `t` are independent of all observations at the lengths `u ≥ Re^{-t}`."

Form: the chain is followed from any length `s ≤ R`, `s < ∞`, with the random value `h_s` there. For a base with `R < ∞` and `s = R` this is the paper's sentence, since then
`h_R = h` almost surely. For `s < R`, and for the base `(∞, 0)`, it is the same equation for the observations that belong to `(s, h_s)`, by part (i); this is how the paper uses the
lemma at lines 6473 and 8901, where `B` has to be independent of all observations at lengths `≥ s` (this is the last clause with `t = 0`). The proof is the same: `B` is a
martingale for the σ-algebras of the coarse observations. That `h` is *the* solution is `ObservationChain.partUnique.Stmt`. -/
def ObservationChain.partEquation.Stmt : Prop :=
  ∀ (N : ℕ) [NeZero N] (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ) (R : ℝ≥0∞) (h : TorusField N), 0 ≤ ε → ε ≤ 1 / 5 → IsFerroParam g (-lam) → IsChainBase R h →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (φ : Ω → TorusField N) (H : ℝ → Ω → TorusField N), IsTorusChain N ε g lam R h φ H P →
    ∀ s ∈ chainLengths R, ∃ B : TorusSite N → ℝ≥0 → Ω → ℝ, IsSiteNoise B P ∧
      (∀ᵐ ω ∂P, IsChainPath N ε g lam s (noisePath B ω) (H s ω) fun r => H r ω) ∧
      ∀ t : ℝ≥0, IndepFun (fun ω (p : TorusSite N × ℝ≥0) => B p.1 (t + p.2) ω - B p.1 t ω) (obsPath H (coarseLengths (s * Real.exp (-t)) R)) P

/-- **Lemma 9.7(iii), uniqueness of the solution** (`l.src.chain`, lines 2962, 2994). Paper: "the process `t ↦ h_r` is *the* solution"; "the drift is Lipschitz, and the solution is
unique". For every continuous path `w` of the Brownian motion and every initial value there is exactly one solution on `0 < r ≤ R`. The solution as a function of the initial value,
for a fixed path, is the object of Lemma 9.8. -/
def ObservationChain.partUnique.Stmt : Prop :=
  ∀ (N : ℕ) [NeZero N] (ε : ℝ) (g : ℝ≥0∞) (lam R : ℝ), 0 ≤ ε → ε ≤ 1 / 5 → IsFerroParam g (-lam) → 0 < R →
    ∀ w : TorusSite N → ℝ≥0 → ℝ, (∀ x, Continuous (w x)) → ∀ k : TorusField N,
      ∃ U : ℝ → TorusField N, IsChainPath N ε g lam R w k U ∧ ∀ U', IsChainPath N ε g lam R w k U' → ∀ r ∈ Set.Ioc 0 R, U' r = U r

/-! ### Infinite volume -/

/-- **The chain of observations in infinite volume** (unnumbered, paragraph "Infinite volume", line 2999). Paper: "Part (i) also holds for the free state on `ℤ³` at a mass `λ ≥ λ_c`
without cutoff. For every `r > 0`, given `(h_u)_{u ≥ r}` the field has the law `E_{r,h_r}`, and so `E[φ | (h_u)_{u ≥ r}] = m_r(h_r)`. This law exists, because
`sup_x E[h_r(x)²] < ∞` and hence `h_r` almost surely grows at most like a power of `|x|`."

Form: `IsLatticeConditionalChain` contains the law of the field and, as in part (i), that of the finer observations; the formula for the conditional mean is its case `F(φ) = φ(x)`.
The almost sure existence of `E_{r,h_r}`, the growth of `h_r` and the absolute convergence of `D_r φ` are asserted. "Growth like a power" is taken with the exponent `1`: all
moments of `h_r(x)` are bounded, so `h_r` grows more slowly than `|x|`, and Section 9 needs sources of at most linear growth (line 2728). -/
def LatticeObservationChain.Stmt : Prop :=
  ∀ (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ), 0 ≤ ε → ε ≤ 1 / 5 → IsFerroParam g (-lam) → criticalMass ε g ≤ lam →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (φ : Ω → Field) (H : ℝ → Ω → Field), IsLatticeChain ε g lam ⊤ 0 φ H P →
    ∀ r : ℝ, 0 < r →
      IsLatticeConditionalChain ε g lam r ⊤ φ H P ∧
      ∀ᵐ ω ∂P, LatticeLawExists ε g lam (cutKernel ε r) (H r ω) ∧ (∃ a, HasGrowth a 1 (H r ω)) ∧
        ∀ x, Summable fun y => cutKernel ε r (x - y) * φ ω y

/-! ### Background -/

/-- **Existence of the chain** (background; the paper takes it for granted at line 2954). For every base on a torus, and on `ℤ³` for every base for which the law of the field exists,
there is a probability space with a field and observations that belong to the base. It needs a centred Gaussian process with the covariance `D_{max(r,r'),R}(x,y)` (positive
semidefinite, since `D_{r,R}` is an integral of heat kernels over the lengths between `r` and `R`) and its continuous version. -/
def ObservationChainExists.Stmt : Prop :=
  (∀ (N : ℕ) [NeZero N] (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ) (R : ℝ≥0∞) (h : TorusField N), 0 ≤ ε → ε ≤ 1 / 5 → IsFerroParam g (-lam) → IsChainBase R h →
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (φ : Ω → TorusField N) (H : ℝ → Ω → TorusField N), IsTorusChain N ε g lam R h φ H P) ∧
  ∀ (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ) (R : ℝ≥0∞) (h : Field), 0 ≤ ε → ε ≤ 1 / 5 → IsFerroParam g (-lam) → IsChainBase R h → CutLawTopExists ε g lam R h →
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (φ : Ω → Field) (H : ℝ → Ω → Field), IsLatticeChain ε g lam R h φ H P

/-- **The law of the field and one observation** (background). In every chain on a torus the pair `(φ, h_r)` has the literal law `torusObsPairLaw`, so means of functions of `φ` and
`h_r` do not depend on the chain. -/
def ObservationPairLaw.Stmt : Prop :=
  ∀ (N : ℕ) [NeZero N] (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ) (R : ℝ≥0∞) (h : TorusField N), 0 ≤ ε → ε ≤ 1 / 5 → IsFerroParam g (-lam) → IsChainBase R h →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (φ : Ω → TorusField N) (H : ℝ → Ω → TorusField N), IsTorusChain N ε g lam R h φ H P →
    ∀ r ∈ chainLengths R, P.map (fun ω => (φ ω, H r ω)) = torusObsPairLaw N ε g lam r R h

end Phi44Eps
