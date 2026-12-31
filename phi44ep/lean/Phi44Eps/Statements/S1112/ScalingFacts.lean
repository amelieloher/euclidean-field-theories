module

public import Phi44Eps.Statements.S1112.ScalingStatements
public import Phi44Eps.Statements.S9.Amplitude

/-!
# Section 11: facts of the running text, and steps of long proofs

Paper `paper/phi44eps.tex`, lines 3786–3793, 3839–3843, 3849–3867, 3957–4070, 4146–4205.

* Facts which the paper states in the running text and uses in several proofs: the local limit theorem `LatticeLocalLimit` (e.scal.llt), the asymptotics of the Green function `GreenKernelAsymptotics`
  (e.scal.riesz), the size of the observation `CriticalObservationMoments` (e.scal.obs), the second moment `RescaledSecondMoment` (e.scal.second), the symmetries of the limit
  `ScalingLimitSymmetry` (line 3849) and `ScalingLimitNotGaussian` (line 3853).
* One step of the proof of Proposition 11.5 (1500 words): `ObservationCoupling`, the result of its Steps 1 and 2 (e.scal.difference, e.scal.amp at `ℓ = 1`).
* The rate at one point (e.thm.Dpoint), `ScalingPointRate`, with the reproducing functions `ψ_n` and `ReproducingKernel` (e.scal.reproduce, e.scal.kernelsize).
-/

@[expose] public noncomputable section

open MeasureTheory Filter ProbabilityTheory
open scoped ENNReal Topology

namespace Phi44Eps

/-! ### Kernels -/

/-- The local limit theorem (e.scal.llt, line 3859): "for `r ≥ 1` and `x ∈ ℤ³`, `|K_r(x) - k_r(x)| ≤ C r⁻⁵ (1 + |x|/r)⁻⁵`, `k_r(x) = (4πr²)^{-3/2} e^{-|x|²/(4r²)}`." A background fact.
Section 10 states the bound of line 3649, with an exponential weight, as `LatticeHeatKernelLimit.Stmt` (`S10/Calculus.lean`); with `z = x/r` it implies this one. -/
def LatticeLocalLimit.Stmt : Prop :=
  ∃ C : ℝ, ∀ r : ℝ, 1 ≤ r → ∀ x : Site,
    |smoothingKernel r x - spaceHeatKernel r (siteToSpace x)| ≤ C * r ^ (-5 : ℝ) * (1 + siteNorm x / r) ^ (-5 : ℝ)

/-- The Green function at large distances (e.scal.riesz, line 3866): "`|A⁻¹(x) - 𝒢(x)| ≤ C|x|^{α-5}`, `0 ≠ x ∈ ℤ³`", with one constant for all `0 ≤ ε < 1`. -/
def GreenKernelAsymptotics.Stmt : Prop :=
  ∃ C : ℝ, ∀ ε : ℝ, 0 ≤ ε → ε < 1 → ∀ x : Site, x ≠ 0 → |greenKernel ε x - rieszKernel ε (siteToSpace x)| ≤ C * siteNorm x ^ (alphaExp ε - 5)

/-- `A⁻¹(x) > 0` at every site (background; from the formula of line 3864; the paper divides by `A⁻¹(x)` in line 4204): `A⁻¹ = Γ(α/2)⁻¹ ∫ t^{α/2-1} e^{tΔ} dt` (`GreenSubordination.Stmt`), and the heat kernel is positive
at every site for `t > 0`. -/
def GreenKernelPositive.Stmt : Prop := ∀ ε : ℝ, 0 ≤ ε → ε < 1 → ∀ x : Site, 0 < greenKernel ε x

/-! ### Bounds that are uniform in the length -/

/-- The size of the observation (e.scal.obs, line 3790), in the proof of Lemma 11.1 and used again in that of Proposition 11.5: "`E[e^{s h_r(x)}] ≤ exp(C s² r^{-3-α})`, `s ∈ ℝ`, `x ∈ ℤ³`, `r ≥ 1`",
for the observations of the critical field. -/
def CriticalObservationMoments.Stmt : Prop :=
  ∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ g : ℝ≥0∞, 0 < g →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (φ : Ω → Field) (H : ℝ → Ω → Field), IsLatticeChain ε g (criticalMass ε g) ⊤ 0 φ H P →
      ∀ (s : ℝ) (x : Site) (r : ℝ), 1 ≤ r →
        Integrable (fun ω => Real.exp (s * H r ω x)) P ∧ ∫ ω, Real.exp (s * H r ω x) ∂P ≤ Real.exp (C * s ^ 2 * r ^ (-3 - alphaExp ε))

/-- The second moment of an average (e.scal.second, line 3841): "`E[Φ_R(f)²] ≤ C_a ‖f‖²_∞` if `f` is supported in `[-a,a]³` and `R ≥ 1`, and `Φ(f)` has the same bound." `M` is any number that
bounds `|f|`. -/
def RescaledSecondMoment.Stmt : Prop :=
  ∃ (C : ℝ → ℝ) (ε₀ : ℝ), 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
    ∀ (a M : ℝ) (f : Space → ℝ), IsCc f → SupportedInCube a f → (∀ x, |f x| ≤ M) →
      (∀ g : ℝ≥0∞, 0 < g → ∀ R : ℝ, 1 ≤ R →
        Integrable (fun φ => rescaledField ε R f φ ^ 2) (criticalLaw ε g) ∧ ∫ φ, rescaledField ε R f φ ^ 2 ∂criticalLaw ε g ≤ C a * M ^ 2) ∧
      Integrable (fun y => y ^ 2) (scalingLaw₁ ε f) ∧ ∫ y, y ^ 2 ∂scalingLaw₁ ε f ≤ C a * M ^ 2

/-! ### Properties of the limit -/

/-- The symmetries of the limit (line 3849): "Since `W_*` is invariant under translations and orthogonal transformations (Lemma `l.fix.limits`), so is the law of `Φ`. … `Φ(f)` and `Φ(f^s)` have the
same law, jointly in `f`. This is the invariance under `Φ ↦ s^{(3-α)/2} Φ(s·)`." The clauses are those of Theorem D. -/
def ScalingLimitSymmetry.Stmt : Prop :=
  ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ (k : ℕ) (f : Fin k → Space → ℝ), (∀ i, IsCc (f i)) →
    (∀ v : Space, scalingLaw ε (fun i x => f i (x - v)) = scalingLaw ε f) ∧
    (∀ T : Space ≃ₗᵢ[ℝ] Space, scalingLaw ε (fun i x => f i (T x)) = scalingLaw ε f) ∧
    ∀ s : ℝ, 0 < s → scalingLaw ε (fun i => dilateTest ε s (f i)) = scalingLaw ε f

/-- The limit is not Gaussian (line 3853): "Let `0 ≤ f ∈ C_c(ℝ³)` with `f ≥ 1` on `[-1/2,1/2]³`. … `3E[Φ_R(f)²]² - E[Φ_R(f)⁴] ≥ c g_R ≥ cε`. The left side converges to minus the fourth cumulant of
`Φ(f)`. So this cumulant is not zero." The bound `cε` is asserted for the limit. -/
def ScalingLimitNotGaussian.Stmt : Prop :=
  ∃ c ε₀ : ℝ, 0 < c ∧ 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
    ∀ f : Space → ℝ, IsCc f → (∀ x, 0 ≤ f x) → (∀ x : Space, (∀ k, |x k| ≤ 1 / 2) → 1 ≤ f x) →
      Integrable (fun y => y ^ 4) (scalingLaw₁ ε f) ∧ (∫ y, y ∂scalingLaw₁ ε f) = 0 ∧
      c * ε ≤ 3 * (∫ y, y ^ 2 ∂scalingLaw₁ ε f) ^ 2 - ∫ y, y ^ 4 ∂scalingLaw₁ ε f

/-! ### The coupling of the observations -/

/-- The observations of the critical fields and of the fixed point, driven by the same noise: the result of Steps 1 and 2 of the proof of Proposition 11.5 at `ℓ = 1` (e.scal.star, e.scal.amp,
e.scal.difference, lines 3957–4056). For every `ε` there is one random function `η = η*_1` on `ℝ³`, whose law depends only on `ε`, with moments `E[[η]_x^b] ≤ C_b` of the `C²` amplitude. For every
`g` and `R ≥ R_g` there is on the same probability space a field `η'` with the law of the observation `h_R` of the critical field, and
`E|R^{(3+α)/2} η'(y) - η(y/R)|^b ≤ C_b 𝓔_R^b`, `y ∈ ℤ³`.

* The paper takes `(Ω, P)` to be a white noise on `ℝ³ × [1,∞)`. Steps 3 and 4 of its proof use of the two processes only what is stated here.
* "The law of `h_R`" is that of any chain of observations of the critical field. -/
def ObservationCoupling.Stmt : Prop :=
  ∃ (C : ℝ → ℝ) (c₀ R₀ : ℝ), 0 < c₀ ∧ 0 < R₀ ∧ ∀ c₁ : ℝ, c₀ ≤ c₁ → ∀ Rstar : ℝ, R₀ ≤ Rstar → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (η : Ω → Space → ℝ),
      IsProbabilityMeasure P ∧ (∀ y, Measurable fun ω => η ω y) ∧ (∀ᵐ ω ∂P, IsC2Source (η ω)) ∧
      (∀ b : ℝ, 1 ≤ b → ∀ x : Space, ∫⁻ ω, ENNReal.ofReal (c2Amplitude (η ω) x ^ b) ∂P ≤ ENNReal.ofReal (C b)) ∧
      ∀ g : ℝ≥0∞, 0 < g → ∀ R : ℝ, lateLength Rstar ε g ≤ R →
        ∃ η' : Ω → Field, Measurable η' ∧
          (∀ (Ω' : Type) [MeasurableSpace Ω'] (P' : Measure Ω') (φ : Ω' → Field) (H : ℝ → Ω' → Field),
            IsLatticeChain ε g (criticalMass ε g) ⊤ 0 φ H P' → P.map η' = P'.map (H R)) ∧
          ∀ b : ℝ, 1 ≤ b → ∀ y : Site,
            ∫⁻ ω, ENNReal.ofReal (|R ^ ((3 + alphaExp ε) / 2) * η' ω y - η ω (scaledSite R y)| ^ b) ∂P ≤
              ENNReal.ofReal (C b * lateError c₁ Rstar ε g R ^ b)

/-! ### The rate at one point -/

/-- `ψ_n(t) = π⁻¹ (1-t²)^{5/2} (1 + 2 ∑_{j=1}^{n+6} cos(jπ/2) cos(j arccos t))` for `|t| < 1`, and `0` for `|t| ≥ 1` (line 4146). -/
def reproducingKernel (n : ℕ) (t : ℝ) : ℝ :=
  if |t| < 1 then
    (1 - t ^ 2) ^ (5 / 2 : ℝ) / Real.pi * (1 + 2 * ∑ j ∈ Finset.Icc 1 (n + 6), Real.cos (j * Real.pi / 2) * Real.cos (j * Real.arccos t))
  else 0

/-- The functions `ψ_n` (e.scal.reproduce and e.scal.kernelsize, lines 4149–4159): "If `f` is a polynomial of degree at most `n`, then `∫ψ_n(t) f(t) dt = f(0)`"; "`ψ_n ∈ C²(ℝ)` and
`|∂^j ψ_n| ≤ C(1+n)^{1+j}`, `j = 0,1,2`." A fact of calculus. -/
def ReproducingKernel.Stmt : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
    ContDiff ℝ 2 (reproducingKernel n) ∧ (∀ j : ℕ, j ≤ 2 → ∀ t : ℝ, |iteratedDeriv j (reproducingKernel n) t| ≤ C * (1 + n) ^ (1 + j)) ∧
    ∀ f : Polynomial ℝ, f.natDegree ≤ n → ∫ t, reproducingKernel n t * f.eval t = f.eval 0

/-- The rate at one point (e.thm.Dpoint, lines 316 and 4163): "`|E[φ(0)φ(x)]/A⁻¹(x) - 𝒜(ε)| ≤ C 𝓔_{|x|} (1 + log(1/𝓔_{|x|}))^{10}`, `|x| ≥ R_g`." It is a clause of Theorem D. The denominator is positive (`GreenKernelPositive.Stmt`). The paper proves it from
11.3, the second part of 11.5, 11.6, and the functions `ψ_n`. -/
def ScalingPointRate.Stmt : Prop :=
  ∃ C c₀ R₀ : ℝ, 0 < c₀ ∧ 0 < R₀ ∧ ∀ c₁ : ℝ, c₀ ≤ c₁ → ∀ Rstar : ℝ, R₀ ≤ Rstar → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
    ∀ g : ℝ≥0∞, 0 < g → ∀ x : Site, lateLength Rstar ε g ≤ siteNorm x →
      0 < greenKernel ε x ∧
      |twoPoint (criticalLaw ε g) x / greenKernel ε x - amplitude ε| ≤
        C * (lateError c₁ Rstar ε g (siteNorm x) * (1 + Real.log (1 / lateError c₁ Rstar ε g (siteNorm x))) ^ 10)

/-! ### Checks -/

theorem reproducingKernel_eq_zero {n : ℕ} {t : ℝ} (h : 1 ≤ |t|) : reproducingKernel n t = 0 := by
  simp [reproducingKernel, not_lt.2 h]

end Phi44Eps
