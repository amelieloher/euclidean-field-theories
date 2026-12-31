module

public import Phi44Eps.Defs.S1112.CutoffFixedPoint
public import Phi44Eps.Defs.S9.Chain
public import Phi44Eps.Defs.S5.Moments
public import Mathlib.Analysis.Complex.Basic

/-!
# Section 11: the scaling limit and its rates, numbered statements

Paper `paper/phi44eps.tex`, Lemmas 11.1, 11.3, 11.4, 11.6, Propositions 11.2, 11.5, 11.7 (lines 3772–4218). The facts of the running text and the steps of the proofs that are stated
separately are in `ScalingFacts.lean`.

**Constants.** `ε₀` is the paper's `ε_*`, "a small absolute constant" (line 3760), and `C` is an absolute constant; a constant that depends on a parameter is a function of it, chosen before
`ε`. The length `R_*` occurs in 11.1 and, through `R_g`, in 11.5, and the constant `c₁` of the rate `ϖ = ε - c₁ε²` in 11.5. These two statements hold for all `R_* ≥ R₀` and all `c₁ ≥ c₀`,
and `ε₀` is chosen after both. Their constants `C` do not depend on `R_*` and `c₁`: if a bound holds for `R₀` and `c₀` with a constant, it holds for larger values with the same constant,
because `R_g` and `𝓔_R` increase in `R_*` and in `c₁` (for `R ≥ R_g`).

**The objects.** The critical field has the law `criticalLaw ε g`, and `E_{R}` is `criticalCutLaw ε g R 0`. All statements about `Φ` read it through its joint laws `scalingLaw ε f`, as Theorem D
does. `f^s` is `dilateTest ε s f`.
-/

@[expose] public noncomputable section

open MeasureTheory Filter ProbabilityTheory
open scoped ENNReal Topology

namespace Phi44Eps

/-- `f` vanishes outside the cube `[-a,a]³`. -/
def SupportedInCube (a : ℝ) (f : Space → ℝ) : Prop := ∀ x : Space, (∃ k, a < |x k|) → f x = 0

/-- **Lemma 11.1, Removing the cutoff** (`l.scal.remove`, line 3772). "Let `0 < ε < ε_*`, `0 < g ≤ ∞` and `a ≥ 1`, and let `f ∈ C_c(ℝ³)` be supported in `[-a,a]³` with `|f| ≤ a`. For the critical
field and all `R ≥ 1` and `ℓ ≥ 1` with `ℓR ≥ R_*`, `|log E[e^{Φ_R(f)}] - log E_{ℓR}[e^{Φ_R(f)}]| ≤ C_a ℓ^{-(3-α)/2}`."

Both exponentials are integrable (rule J). -/
def RemoveCutoff.Stmt : Prop :=
  ∃ (C : ℝ → ℝ) (R₀ : ℝ), 0 < R₀ ∧ ∀ Rstar : ℝ, R₀ ≤ Rstar → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ g : ℝ≥0∞, 0 < g →
    ∀ (a : ℝ) (f : Space → ℝ), 1 ≤ a → IsCc f → SupportedInCube a f → (∀ x, |f x| ≤ a) → ∀ R ℓ : ℝ, 1 ≤ R → 1 ≤ ℓ → Rstar ≤ ℓ * R →
      Integrable (fun φ => Real.exp (rescaledField ε R f φ)) (criticalLaw ε g) ∧
      Integrable (fun φ => Real.exp (rescaledField ε R f φ)) (criticalCutLaw ε g (ℓ * R) 0) ∧
      |Real.log (∫ φ, Real.exp (rescaledField ε R f φ) ∂criticalLaw ε g) - Real.log (∫ φ, Real.exp (rescaledField ε R f φ) ∂criticalCutLaw ε g (ℓ * R) 0)| ≤
        C a * ℓ ^ (-((3 - alphaExp ε) / 2))

/-- **Proposition 11.2, Existence of the limit** (`p.scal.limit`, line 3823). "For `0 < ε < ε_*` there is a random distribution `Φ` on `ℝ³` such that, for every `0 < g ≤ ∞`, the fields `Φ_R` of the
critical field converge to `Φ` in the sense of Theorem `t.scaling`. For `f, q ∈ C_c(ℝ³)`, `log E[e^{Φ(f)}] = lim_{ℓ→∞} W_*(f^{1/ℓ})` and `E[Φ(f)Φ(q)] = lim_{ℓ→∞} d²W_*(0)[f^{1/ℓ}, q^{1/ℓ}]`."

* `scalingLaw ε f` is one law for every `ε` and `f`, and the convergence is asserted for every `g`. So the limit does not depend on `g`.
* The integrability of `e^{Φ(f)}` and `Φ(f)Φ(q)` is contained in `ConvergesWithMoments`. -/
def ScalingLimitExists.Stmt : Prop :=
  ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
    (∃ P : Measure DistributionSample, IsScalingField ε P) ∧
    (∀ g : ℝ≥0∞, 0 < g → ∀ (k : ℕ) (f : Fin k → Space → ℝ), (∀ i, IsCc (f i)) →
      ConvergesWithMoments (fun R : ℝ => rescaledLaw ε g R f) atTop (scalingLaw ε f)) ∧
    (∀ f : Space → ℝ, IsCc f →
      Tendsto (fun ℓ : ℝ => fixedW ε (dilateTest ε ℓ⁻¹ f)) atTop (𝓝 (Real.log (∫ y, Real.exp y ∂scalingLaw₁ ε f)))) ∧
    ∀ f q : Space → ℝ, IsCc f → IsCc q →
      Tendsto (fun ℓ : ℝ => fixedWDeriv ε 0 ![dilateTest ε ℓ⁻¹ f, dilateTest ε ℓ⁻¹ q]) atTop (𝓝 (∫ y, y 0 * y 1 ∂scalingLaw ε ![f, q]))

/-- **Lemma 11.3, The covariance of the limit** (`l.scal.cov`, line 3871). "Let `0 < ε < ε_*`. There is a number `𝒜(ε)` with `1 - Cε ≤ 𝒜(ε) ≤ 1` such that the covariance of `Φ` is
`𝒜(ε)(-Δ)^{-α/2}`. For every `ψ ∈ C_c(ℝ³)`, `lim_{ℓ→∞} χ̄_* ℓ^α ∫ψ(ℓz) dP_*(z) = 𝒜(ε) ∫ψ(x) 𝒢(x) dx`."

* `𝒜(ε)` is the literal limit `amplitude ε`. Its definition is a limit for the coupling `g = 1`; the first clause asserts that this limit exists, for every `g`, and is the same number.
* The covariance is asserted as in Theorem D, with the absolute convergence of the double integral.
* The left side of the last formula is `∫ψ d𝒫_ℓ` with the measure `fixedCutCov ε ℓ` of e.ampl.data. -/
def LimitCovariance.Stmt : Prop :=
  ∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
    (∀ g : ℝ≥0∞, 0 < g →
      Tendsto (fun R : ℝ => (∑ x ∈ siteBall R, twoPoint (criticalLaw ε g) x) / ∑ x ∈ siteBall R, greenKernel ε x) atTop (𝓝 (amplitude ε))) ∧
    1 - C * ε ≤ amplitude ε ∧ amplitude ε ≤ 1 ∧
    (∀ f q : Space → ℝ, IsCc f → IsCc q →
      Integrable (fun z : Space × Space => f z.1 * rieszKernel ε (z.1 - z.2) * q z.2) ∧
      ∫ y, y 0 * y 1 ∂scalingLaw ε ![f, q] = amplitude ε * rieszForm ε f q) ∧
    ∀ ψ : Space → ℝ, IsCc ψ → Integrable (fun x => ψ x * rieszKernel ε x) ∧
      Tendsto (fun ℓ : ℝ => fixedScaledChi ε * ℓ ^ alphaExp ε * ∫ z, ψ (ℓ • z) ∂fixedProfile ε) atTop (𝓝 (amplitude ε * ∫ x, ψ x * rieszKernel ε x))

/-- The drift `α d_u (K_u m_u(h))(x) / u` of the observation of the critical field at the length `u`, for the source `h` (e.scal.innov, line 3916). -/
def observationDrift (ε : ℝ) (g : ℝ≥0∞) (u : ℝ) (h : Field) (x : Site) : ℝ :=
  alphaExp ε * cutMass ε u * (∑' y, smoothingKernel u (x - y) * fieldMean (criticalCutLaw ε g u h) y) / u

/-- The process `ζ̃_r = h_r - ∫_r^∞ α d_u K_u m_u(h_u) du/u` (e.scal.innov, line 3916), for the observations `H`. -/
def innovation {Ω : Type*} (ε : ℝ) (g : ℝ≥0∞) (H : ℝ → Ω → Field) (r : ℝ) (ω : Ω) (x : Site) : ℝ :=
  H r ω x - ∫ u in Set.Ioi r, observationDrift ε g u (H u ω) x

/-- **Lemma 11.4, The equation of the observation** (`l.scal.innov`, line 3912). "For the critical field let `ζ̃_r = h_r - ∫_r^∞ α d_u K_u m_u(h_u) du/u`, `r > 0`. Then `(ζ̃_r)_{r>0}` has the law of
`(ζ_r)_{r>0}`: it is a centred Gaussian process with `cov(ζ̃_r, ζ̃_{r'}) = D_{max(r,r')}`."

* `(φ, H)` is any chain of observations of the critical field, that is, of the base `(∞, 0)`; `IsLatticeChain` is e.obs (line 184).
* The integral converges absolutely almost surely, for all `r > 0` and `x`; for almost every `u` the law with the source `h_u` exists and the sums over `y` converge absolutely: this is asserted.
* The almost sure continuity in `r` is part of `IsGaussianNoise`; the paper's proof has it ("`ζ̃` is a continuous martingale", line 3936). -/
def ObservationInnovation.Stmt : Prop :=
  ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ g : ℝ≥0∞, 0 < g →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (φ : Ω → Field) (H : ℝ → Ω → Field), IsLatticeChain ε g (criticalMass ε g) ⊤ 0 φ H P →
      (∀ᵐ ω ∂P, ∀ x : Site,
        (∀ᵐ u ∂volume.restrict (Set.Ioi (0 : ℝ)), LatticeLawExists ε g (criticalMass ε g) (cutKernel ε u) (H u ω) ∧
          Summable fun y => smoothingKernel u (x - y) * fieldMean (criticalCutLaw ε g u (H u ω)) y) ∧
        ∀ r : ℝ, 0 < r → IntegrableOn (fun u => observationDrift ε g u (H u ω) x) (Set.Ioi r)) ∧
      IsGaussianNoise (Set.Ioi 0) (fun r r' x y => cutKernel ε (max r r') (x - y)) (innovation ε g H) P

/-- **Proposition 11.5, Rate for averages**, first part (`p.scal.rate`, line 3944). "Let `0 < ε < ε_*`, `0 < g ≤ ∞`, `a ≥ 1` and `R ≥ R_g`, and let `f, q ∈ C²_c(ℝ³)` be supported in `[-a,a]³`.
Then (e.thm.Drate) holds with a constant that depends only on `a` and the `C²` norm of `f`": `|log E[e^{Φ_R(f)}] - log E[e^{Φ(f)}]| ≤ C_f 𝓔_R`.

The support and the `C²` norm are measured by one number `a`, as in Theorem D (`IsC2Test a f`): the constant is a function `C a`. -/
def AverageRate.partLaplace.Stmt : Prop :=
  ∃ (C : ℝ → ℝ) (c₀ R₀ : ℝ), 0 < c₀ ∧ 0 < R₀ ∧ ∀ c₁ : ℝ, c₀ ≤ c₁ → ∀ Rstar : ℝ, R₀ ≤ Rstar → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
    ∀ g : ℝ≥0∞, 0 < g → ∀ (a : ℝ) (f : Space → ℝ), IsC2Test a f → ∀ R : ℝ, lateLength Rstar ε g ≤ R →
      Integrable (fun φ => Real.exp (rescaledField ε R f φ)) (criticalLaw ε g) ∧ Integrable (fun y => Real.exp y) (scalingLaw₁ ε f) ∧
      |Real.log (∫ φ, Real.exp (rescaledField ε R f φ) ∂criticalLaw ε g) - Real.log (∫ y, Real.exp y ∂scalingLaw₁ ε f)| ≤ C a * lateError c₁ Rstar ε g R

/-- **Proposition 11.5, Rate for averages**, second part (`p.scal.rate`, e.scal.covrate, line 3948). "`|E[Φ_R(f)Φ_R(q)] - E[Φ(f)Φ(q)]| ≤ C_a ‖f‖_{C²} ‖q‖_{C²} 𝓔_R`."

`B` and `B'` are any numbers that bound the derivatives of `f` and `q` of order at most two. The bound is explicit in them, because the proof of (e.thm.Dpoint) applies it to functions whose
norms are large (line 4170). -/
def AverageRate.partCovariance.Stmt : Prop :=
  ∃ (C : ℝ → ℝ) (c₀ R₀ : ℝ), 0 < c₀ ∧ 0 < R₀ ∧ ∀ c₁ : ℝ, c₀ ≤ c₁ → ∀ Rstar : ℝ, R₀ ≤ Rstar → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
    ∀ g : ℝ≥0∞, 0 < g → ∀ (a B B' : ℝ) (f q : Space → ℝ), 1 ≤ a → ContDiff ℝ 2 f → ContDiff ℝ 2 q → SupportedInCube a f → SupportedInCube a q →
      (∀ i : ℕ, i ≤ 2 → ∀ x, ‖iteratedFDeriv ℝ i f x‖ ≤ B) → (∀ i : ℕ, i ≤ 2 → ∀ x, ‖iteratedFDeriv ℝ i q x‖ ≤ B') →
      ∀ R : ℝ, lateLength Rstar ε g ≤ R →
        Integrable (fun φ => rescaledField ε R f φ * rescaledField ε R q φ) (criticalLaw ε g) ∧ Integrable (fun y => y 0 * y 1) (scalingLaw ε ![f, q]) ∧
        |∫ φ, rescaledField ε R f φ * rescaledField ε R q φ ∂criticalLaw ε g - ∫ y, y 0 * y 1 ∂scalingLaw ε ![f, q]| ≤ C a * B * B' * lateError c₁ Rstar ε g R

/-- **Lemma 11.6, Analyticity along lattice directions** (`l.scal.analytic`, line 4106). "There is an absolute constant `C` such that the following holds for `R ≥ C`. Let `v ∈ {e₁, e₁+e₂, e₁+e₃}`, and let
`x ∈ ℤ³` with `x·v ≥ R/2`. Then there is a holomorphic function `F` on the disc `{|w| < R/20}` with `|F(w)| ≤ C R^{α-3}` and `F(j) = G_∞(x + jv)` for all integers `j` with `|j| < R/20`." -/
def TwoPointAnalytic.Stmt : Prop :=
  ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ g : ℝ≥0∞, 0 < g → ∀ R : ℝ, C ≤ R →
    ∀ v ∈ ({![1, 0, 0], ![1, 1, 0], ![1, 0, 1]} : Set Site), ∀ x : Site, R / 2 ≤ ((∑ k, x k * v k : ℤ) : ℝ) →
      ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (Metric.ball 0 (R / 20)) ∧ (∀ w ∈ Metric.ball (0 : ℂ) (R / 20), ‖F w‖ ≤ C * R ^ (alphaExp ε - 3)) ∧
        ∀ j : ℤ, |(j : ℝ)| < R / 20 → F j = (twoPoint (criticalLaw ε g) (x + j • v) : ℂ)

/-- `((-Δ)^{-3/4} q)(x) = ∫ 𝒢(x-y) q(y) dy` with the kernel at `α = 3/2` (line 4217). -/
def rieszPotential (q : Space → ℝ) (x : Space) : ℝ := ∫ y, rieszKernel 0 (x - y) * q y

/-- **Proposition 11.7, The fourth cumulant** (`p.scal.four`, line 4212). "Let `Φ` be the field of Theorem `t.scaling`, which depends on `ε`. For `q₁,…,q₄ ∈ C_c(ℝ³)`, as `ε ↓ 0`,
`-(1/ε) cum(Φ(q₁),…,Φ(q₄)) → (4π²/3) ∫ ∏ᵢ ((-Δ)^{-3/4} qᵢ)(x) dx`."

The moments in the cumulant exist for small `ε`, and the integrals on the right side converge absolutely. -/
def ScalingFourthCumulant.Stmt : Prop :=
  ∀ q : Fin 4 → Space → ℝ, (∀ i, IsCc (q i)) →
    (∀ᶠ ε in 𝓝[>] (0 : ℝ), HasJointMoments (scalingLaw ε q) fun (i : Fin 4) (y : Fin 4 → ℝ) => y i) ∧
    (∀ i x, Integrable fun y => rieszKernel 0 (x - y) * q i y) ∧ Integrable (fun x => ∏ i, rieszPotential (q i) x) ∧
    Tendsto (fun ε : ℝ => -(1 / ε) * jointCumulant (scalingLaw ε q) fun i y => y i) (𝓝[>] 0) (𝓝 (4 * Real.pi ^ 2 / 3 * ∫ x, ∏ i, rieszPotential (q i) x))

end Phi44Eps
