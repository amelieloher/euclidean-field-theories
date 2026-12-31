module

public import Phi44Eps.Statements.S9.ChainStatements
public import Phi44Eps.Statements.S9.Amplitude
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# The dependence on the coarse observation, and the size of the observation: Lemmas 9.8 and 9.9

Paper `paper/phi44eps.tex`, `l.src.tangent` (line 3003), `l.src.size` (3033) with e.src.sizehyp (3028), and the remark at line 3076.

**Lemma 9.8.** For a fixed path `w` of the Brownian motion the chain is a deterministic flow `k ↦ U k`, where `U k` is the solution of e.src.sde with the value `k` at `R` (`IsChainPath`; there is exactly one,
`ObservationChain.partUnique.Stmt`). So the lemma is a statement on every continuous path `w`, and `𝒥_r` is the derivative of `k ↦ U k r`.
* `chainResponse N ε g lam u k` is the matrix `α d_u K_u G_u(k)`, the derivative of the drift at the source `k`.
* `chainPropagator N ε g lam r R` is `Π_{r,R} = exp(∫_r^R α d_u K_u G_u du/u)`, the exponential of a matrix. It is a convolution; its kernel is the row `x ↦ Π_{r,R}(x,0)`.

**Lemma 9.9.** "Under either law `E'`, that is, given `h_R = h` or without cutoff": the law given `h_R = h` is that of the observations with the base `(R,h)` (Lemma 9.7(i), line 3031), the law without cutoff has the base `(∞,0)`.
The hypotheses e.src.sizehyp are `HasBallMass` and `HasWeightedMass`, sums in `[0,∞]`. The moments are those of a random amplitude: `HasAmplitudeMoment` contains that it is integrable; on `ℤ³` the observation is almost surely a source,
so that the amplitude is a finite supremum.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix

namespace Phi44Eps

/-! ### Lemma 9.8 -/

section Tangent

variable (N : ℕ) [NeZero N] (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ)

/-- The matrix `α d_u K_u G_u(k)`, the derivative in the source `k` of the drift `α d_u K_u m_u(k)` of the chain (line 3018). -/
def chainResponse (u : ℝ) (k : TorusField N) : Matrix (TorusSite N) (TorusSite N) ℝ :=
  fun x y => alphaExp ε * cutMass ε u * ∑ z, torusSmoothingKernel N u (x - z) * fieldCov (torusCutLaw N ε g lam u k) z y

/-- `Π_{r,R} = exp(∫_r^R α d_u K_u G_u du/u)`, with the covariances `G_u` at zero source (line 3007). The integral is taken in every entry. -/
def chainPropagator (r R : ℝ) : Matrix (TorusSite N) (TorusSite N) ℝ :=
  NormedSpace.exp (Matrix.of fun x y => ∫ u in r..R, chainResponse N ε g lam u 0 x y / u)

end Tangent

/-- **Lemma 9.8, Dependence on the coarse observation** (`l.src.tangent`, line 3003), the equation and the bound. Paper: "In the situation of Lemma 9.7(iii) let `𝒥_r` be the derivative of `h_r` in the initial value `h` for a fixed path of
`B`. Then `𝒥_r = 1 + ∫_r^R α d_u K_u G_u(h_u) 𝒥_u du/u`, `0 ≤ 𝒥_r ≤ Π_{r,R} := exp(∫_r^R α d_u K_u G_u du/u)`, where the inequality is entrywise."

Form. For every continuous path `w` and every family `U` of solutions, `U k` with the value `k` at `R`. The derivative is the Fréchet derivative on `ℝ^𝕋`, given by the matrix `𝒥 r`; that it exists is asserted. The entries of `𝒥` are
continuous in `r`, and those of `u ↦ α d_u K_u G_u(h_u)` too, so the integrals converge. The initial length and value are arbitrary, so the lemma applies to the observations that belong to `(s, h_s)` with a random `h_s` (lines 6515, 8901). -/
def ChainTangent.partBound.Stmt : Prop :=
  ∀ (N : ℕ) [NeZero N] (ε : ℝ) (g : ℝ≥0∞) (lam R : ℝ), 0 ≤ ε → ε ≤ 1 / 5 → IsFerroParam g (-lam) → 0 < R →
    ∀ w : TorusSite N → ℝ≥0 → ℝ, (∀ x, Continuous (w x)) → ∀ U : TorusField N → ℝ → TorusField N, (∀ k, IsChainPath N ε g lam R w k (U k)) →
    ∀ h : TorusField N, ∃ J : ℝ → Matrix (TorusSite N) (TorusSite N) ℝ,
      (∀ r ∈ Set.Ioc 0 R, HasFDerivAt (fun k => U k r) (Matrix.toLin' (J r)).toContinuousLinearMap h) ∧
      (∀ x y, ContinuousOn (fun r => J r x y) (Set.Ioc 0 R)) ∧
      (∀ x y, ContinuousOn (fun u => chainResponse N ε g lam u (U h u) x y) (Set.Ioc 0 R)) ∧
      (∀ r ∈ Set.Ioc 0 R, ∀ x y, J r x y = (1 : Matrix (TorusSite N) (TorusSite N) ℝ) x y + ∫ u in r..R, (chainResponse N ε g lam u (U h u) * J u) x y / u) ∧
      ∀ r ∈ Set.Ioc 0 R, ∀ x y, 0 ≤ J r x y ∧ J r x y ≤ chainPropagator N ε g lam r R x y

/-- **Lemma 9.8, Dependence on the coarse observation** (`l.src.tangent`, e.src.kernel, line 3012), the range of `Π_{r,R}`. Paper: "If `r ≥ 1` and `∑ₓ e^{c₁|x|/u} G_u(x) ≤ C₁ u^α` for `r ≤ u ≤ R`, then
`∑ₓ e^{c|x|/R} Π_{r,R}(x) ≤ C ∑ₓ Π_{r,R}(x) = C exp(∫_r^R α d_u χ_u du/u)`, where `c > 0` and `C` depend on `c₁` and `C₁` only."

Form. `|x|` is the periodic distance, `Π_{r,R}(x,y) = Π_{r,R}(x-y,0) ≥ 0` (asserted), and `χ_u` is the susceptibility of the torus. -/
def ChainTangent.partKernel.Stmt : Prop :=
  ∀ c₁ > (0 : ℝ), ∀ C₁ : ℝ, ∃ c > (0 : ℝ), ∃ C : ℝ, ∀ (N : ℕ) [NeZero N] (ε : ℝ) (g : ℝ≥0∞) (lam r R : ℝ), 0 ≤ ε → ε ≤ 1 / 5 → IsFerroParam g (-lam) → 1 ≤ r → r ≤ R →
    (∀ u ∈ Set.Icc r R, ∑ x : TorusSite N, Real.exp (c₁ * torusNorm x / u) * twoPoint (torusCutLaw N ε g lam u 0) x ≤ C₁ * u ^ alphaExp ε) →
      (∀ x y, 0 ≤ chainPropagator N ε g lam r R x y ∧ chainPropagator N ε g lam r R x y = chainPropagator N ε g lam r R (x - y) 0) ∧
      ∑ x, Real.exp (c * torusNorm x / R) * chainPropagator N ε g lam r R x 0 ≤ C * ∑ x, chainPropagator N ε g lam r R x 0 ∧
      ∑ x, chainPropagator N ε g lam r R x 0 =
        Real.exp (∫ u in r..R, alphaExp ε * cutMass ε u * (∑ x, twoPoint (torusCutLaw N ε g lam u 0) x) / u)

/-! ### Lemma 9.9 -/

section Size

variable {X : Type*}

/-- `∑_{|x| ≤ s} G(x) ≤ C₁ s^α` for all `s ≥ 1`: the first hypothesis in e.src.sizehyp (line 3028), for a function `G ≥ 0` and the distances `ρ(x)` of the sites from the origin. -/
def HasBallMass (ε C₁ : ℝ) (ρ G : X → ℝ) : Prop :=
  ∀ s : ℝ, 1 ≤ s → ∑' x : {x : X // ρ x ≤ s}, ENNReal.ofReal (G x) ≤ ENNReal.ofReal (C₁ * s ^ alphaExp ε)

/-- `∑ₓ (1 + |x|/R) G_R(x) ≤ C₁ R^α`: the second hypothesis in e.src.sizehyp (line 3028), for a function `G ≥ 0`. -/
def HasWeightedMass (ε C₁ R : ℝ) (ρ G : X → ℝ) : Prop :=
  ∑' x, ENNReal.ofReal ((1 + ρ x / R) * G x) ≤ ENNReal.ofReal (C₁ * R ^ alphaExp ε)

variable {Ω : Type*} [MeasurableSpace Ω]

/-- `E[(1 + a)^m] ≤ B` for a random variable `a ≥ 0`, with the integrability. -/
def HasAmplitudeMoment (P : Measure Ω) (a : Ω → ℝ) (m : ℕ) (B : ℝ) : Prop :=
  Integrable (fun ω => (1 + a ω) ^ m) P ∧ ∫ ω, (1 + a ω) ^ m ∂P ≤ B

/-- `Y - E'[Y]` "has the law of `K_{r/2} f` with a random field `f` that satisfies `E'[e^{tf(z)}] ≤ exp(C t² r^{-3-α})` for all `t ∈ ℝ` and all `z`" (e.src.fluct, line 3043). `K x z` is the entry of `K_{r/2}`, and `ν` is the law of `f`.
The mean of `Y` and the sums `K_{r/2} f` converge, which is part of the property. -/
def HasSmoothFluctuation (ε C r : ℝ) (K : X → X → ℝ) (Y : Ω → X → ℝ) (P : Measure Ω) : Prop :=
  (∀ x, Integrable (fun ω => Y ω x) P) ∧ ∃ ν : Measure (X → ℝ), IsProbabilityMeasure ν ∧
    (∀ (t : ℝ) (z : X), Integrable (fun f => Real.exp (t * f z)) ν ∧ ∫ f, Real.exp (t * f z) ∂ν ≤ Real.exp (C * t ^ 2 * r ^ (-3 - alphaExp ε))) ∧
    (∀ᵐ f ∂ν, ∀ x, Summable fun z => K x z * f z) ∧
    P.map (fun ω x => Y ω x - ∫ ω', Y ω' x ∂P) = ν.map fun f x => ∑' z, K x z * f z

end Size

/-- **Lemma 9.9, The size of the observation** (`l.src.size`, line 3033), on tori, with the remark at line 3076. Paper: "We consider `ℤ³` with a mass `λ ≥ λ_c`, or a torus of side `n ≥ R` with `λ > λ_c`. Suppose that there is a constant `C₁`
with" e.src.sizehyp. "Let `1 ≤ r < R`. For every source `h`, every `x` and every `m ≥ 1`
`E[(1+|h_r|_{r,x})^m | h_R = h] ≤ C_m (1 + (r/R)^{(3-α)/2} |h|_{R,x})^m`, `E[(1+|h_r|_{r,x})^m] ≤ C_m`, where `C_m` depends only on `m` and `C₁`. Under either law `E'` … `h_r - E'[h_r]` has the law of `K_{r/2} f` with a random field `f` that satisfies"
e.src.fluct. "Only the first bound in (e.src.size) needs the second hypothesis. The statements without cutoff also hold for `r = R`." Line 3076: "So (e.src.size) also holds for the larger amplitude
`max_{|η| ≤ 2} |r^{|η|} ∇^η h_r|_{r,x}` …, if `h` is measured in the same way at the length `R`."

Form.
* The first part is the law given `h_R = h`: every chain with the base `(R,h)`. The second part is the law without cutoff: every chain with the base `(∞,0)`, for `1 ≤ r ≤ N` (this is `r ≤ R` for an `R ≤ N`).
* `m` is a natural number; for real `m ≥ 1` the bounds follow by Lyapunov's inequality, with another `C_m`.
* The first hypothesis is on the law without cutoff on the same torus. -/
def ObservationSize.partTorus.Stmt : Prop :=
  ∀ C₁ : ℝ, ∃ (C : ℝ) (Cm : ℕ → ℝ), ∀ (N : ℕ) [NeZero N] (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ), 0 ≤ ε → ε ≤ 1 / 5 → IsFerroParam g (-lam) → criticalMass ε g < lam →
    HasBallMass ε C₁ torusNorm (twoPoint (torusCutLawTop N ε g lam ⊤ 0)) →
    (∀ (r R : ℝ) (h : TorusField N), 1 ≤ r → r < R → R ≤ N → HasWeightedMass ε C₁ R torusNorm (twoPoint (torusCutLaw N ε g lam R 0)) →
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (φ : Ω → TorusField N) (H : ℝ → Ω → TorusField N), IsTorusChain N ε g lam (ENNReal.ofReal R) h φ H P →
        HasSmoothFluctuation ε C r (fun x z => torusSmoothingKernel N (r / 2) (x - z)) (H r) P ∧
        ∀ (x : TorusSite N) (m : ℕ), 1 ≤ m →
          HasAmplitudeMoment P (fun ω => torusSourceAmplitude N ε r x (H r ω)) m
            (Cm m * (1 + (r / R) ^ ((3 - alphaExp ε) / 2) * torusSourceAmplitude N ε R x h) ^ m) ∧
          HasAmplitudeMoment P (fun ω => torusDifferenceAmplitude N ε r x (H r ω)) m
            (Cm m * (1 + (r / R) ^ ((3 - alphaExp ε) / 2) * torusDifferenceAmplitude N ε R x h) ^ m)) ∧
    ∀ r : ℝ, 1 ≤ r → r ≤ N → ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (φ : Ω → TorusField N) (H : ℝ → Ω → TorusField N), IsTorusChain N ε g lam ⊤ 0 φ H P →
      HasSmoothFluctuation ε C r (fun x z => torusSmoothingKernel N (r / 2) (x - z)) (H r) P ∧
      ∀ (x : TorusSite N) (m : ℕ), 1 ≤ m →
        HasAmplitudeMoment P (fun ω => torusSourceAmplitude N ε r x (H r ω)) m (Cm m) ∧
        HasAmplitudeMoment P (fun ω => torusDifferenceAmplitude N ε r x (H r ω)) m (Cm m)

/-- **Lemma 9.9, The size of the observation** (`l.src.size`, line 3033), on `ℤ³` with a mass `λ ≥ λ_c`, with the remark at line 3076; see `ObservationSize.partTorus.Stmt` for the text.

Form. As on tori; moreover the observation `h_r` is almost surely a source (at most linear growth), so that its amplitudes are finite suprema. The points `x` are in `ℝ³`. The first hypothesis holds by the infrared bound e.ferro.ir (line 3031);
it is kept, so that the constants depend on `C₁` only. The law without cutoff has no upper limit for `r`. -/
def ObservationSize.partLattice.Stmt : Prop :=
  ∀ C₁ : ℝ, ∃ (C : ℝ) (Cm : ℕ → ℝ), ∀ (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ), 0 ≤ ε → ε ≤ 1 / 5 → IsFerroParam g (-lam) → criticalMass ε g ≤ lam →
    HasBallMass ε C₁ siteNorm (twoPoint (latticeLaw ε g lam 0 0)) →
    (∀ (r R : ℝ) (h : Field), 1 ≤ r → r < R → IsSource h → HasWeightedMass ε C₁ R siteNorm (twoPoint (cutLaw ε g lam R 0)) →
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (φ : Ω → Field) (H : ℝ → Ω → Field), IsLatticeChain ε g lam (ENNReal.ofReal R) h φ H P →
        (∀ᵐ ω ∂P, IsSource (H r ω)) ∧ HasSmoothFluctuation ε C r (fun x z => smoothingKernel (r / 2) (x - z)) (H r) P ∧
        ∀ (x : Space) (m : ℕ), 1 ≤ m →
          HasAmplitudeMoment P (fun ω => sourceAmplitude ε r x (H r ω)) m
            (Cm m * (1 + (r / R) ^ ((3 - alphaExp ε) / 2) * sourceAmplitude ε R x h) ^ m) ∧
          HasAmplitudeMoment P (fun ω => differenceAmplitude ε r x (H r ω)) m
            (Cm m * (1 + (r / R) ^ ((3 - alphaExp ε) / 2) * differenceAmplitude ε R x h) ^ m)) ∧
    ∀ r : ℝ, 1 ≤ r → ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (φ : Ω → Field) (H : ℝ → Ω → Field), IsLatticeChain ε g lam ⊤ 0 φ H P →
      (∀ᵐ ω ∂P, IsSource (H r ω)) ∧ HasSmoothFluctuation ε C r (fun x z => smoothingKernel (r / 2) (x - z)) (H r) P ∧
      ∀ (x : Space) (m : ℕ), 1 ≤ m →
        HasAmplitudeMoment P (fun ω => sourceAmplitude ε r x (H r ω)) m (Cm m) ∧
        HasAmplitudeMoment P (fun ω => differenceAmplitude ε r x (H r ω)) m (Cm m)

/-! ### Checks -/

/-- `Π_{R,R} = 1`. -/
theorem chainPropagator_self (N : ℕ) [NeZero N] (ε : ℝ) (g : ℝ≥0∞) (lam R : ℝ) : chainPropagator N ε g lam R R = 1 := by
  have h : (Matrix.of fun x y => ∫ u in R..R, chainResponse N ε g lam u 0 x y / u : Matrix (TorusSite N) (TorusSite N) ℝ) = 0 := by
    ext x y
    simp
  rw [chainPropagator, h, NormedSpace.exp_zero]

end Phi44Eps
