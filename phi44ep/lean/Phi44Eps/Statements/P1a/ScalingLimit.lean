module

public import Phi44Eps.Defs.P1a.Scaling
public import Mathlib.Probability.Distributions.Gaussian.Real

/-! # Theorem D: the scaling limit (paper `paper/phi44eps.tex`, lines 301–321) -/

@[expose] public section

open MeasureTheory Filter ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Phi44Eps

/-- **Theorem D** (`t.scaling`, line 301). "For `0 < ε < ε_*` there is a random distribution `Φ` on `ℝ³` such that, for every `0 < g ≤ ∞` and every finite family of functions
`f ∈ C_c(ℝ³)`, the critical field satisfies, as `R → ∞`, `Φ_R(f) := R^{-(3+α)/2} ∑ₓ f(x/R)φ(x) → Φ(f)` jointly in law and with all moments. The law of `Φ` is invariant under
translations, orthogonal transformations, and the dilations `Φ ↦ s^{(3-α)/2} Φ(s·)`, `s > 0`. It is not Gaussian. Its covariance is `𝒜(ε)(-Δ)^{-α/2}` with
`𝒜(ε) = 1 - (8π/405) ε² + o(ε²)` as `ε ↓ 0`. With the rate `𝓔_R` in (e.thm.C), `|log E[e^{Φ_R(f)}] - log E[e^{Φ(f)}]| ≤ C_f 𝓔_R` for `f ∈ C²_c(ℝ³)` and `R ≥ R_g`, and
`|E[φ(0)φ(x)]/A⁻¹(x) - 𝒜(ε)| ≤ C 𝓔_{|x|}(1 + log(1/𝓔_{|x|}))^{10}` for `|x| ≥ R_g`. The constant `C_f` depends only on the support and the `C²` norm of `f`."

Differences of form.
* `Φ` is read through the joint laws `scalingLaw ε f` of finite families `(Φ(f_i))_i`, the limits for `g = 1`; `IsScalingField` says that they are those of a random distribution.
  The invariances are stated for these laws: translation, rotation and dilation of `Φ` act on the test functions, `(s^{(3-α)/2}Φ(s·))(f) = Φ(f^s)`.
* The convergence is asserted also for exponential moments, as in the proof (line 3839); this makes `E[e^{Φ(f)}]` finite.
* The covariance: `E[Φ(f)Φ(q)] = 𝒜(ε) ∬ f(x)𝒢(x-y)q(y) dx dy` with the kernel `𝒢` of `(-Δ)^{-α/2}` (line 3867). This determines `𝒜(ε) = amplitude ε`.
* Rule J: `𝒜(ε) = amplitude ε` is a limit of quotients; the statement asserts that the limit exists, for every `g`, and that `A⁻¹(x) > 0`, so that the quotients are those of the paper.
* The thresholds `R_*`, `ε_*`, `c₁` as in Theorem C, with the same `𝓔_R`. The expansion of `𝒜(ε)` is a statement about `ε ↓ 0` and stands alone. -/
def ScalingLimit.Stmt : Prop :=
  Tendsto (fun ε : ℝ => (amplitude ε - 1) / ε ^ 2) (𝓝[>] 0) (𝓝 (-(8 * Real.pi / 405))) ∧
  ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ Rstar : ℝ, R₀ ≤ Rstar →
  ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c₁ : ℝ, c₀ ≤ c₁ →
  ∃ (ε₀ C : ℝ) (K : ℝ → ℝ), 0 < ε₀ ∧
  ∀ ε : ℝ, 0 < ε → ε < ε₀ →
    0 < rateExp c₁ ε ∧ (∀ x : Site, 0 < greenKernel ε x) ∧
    (∃ P : Measure DistributionSample, IsScalingField ε P) ∧
    (∀ g : ℝ≥0∞, 0 < g →
      CriticalObjectsWellDefined ε g ∧
      Tendsto (fun R : ℝ => (∑ x ∈ siteBall R, twoPoint (criticalLaw ε g) x) / ∑ x ∈ siteBall R, greenKernel ε x) atTop (𝓝 (amplitude ε)) ∧
      (∀ (k : ℕ) (f : Fin k → Space → ℝ), (∀ i, IsCc (f i)) →
        ConvergesWithMoments (fun R : ℝ => rescaledLaw ε g R f) atTop (scalingLaw ε f)) ∧
      (∀ (a : ℝ) (f : Space → ℝ), IsC2Test a f → ∀ R : ℝ, lateLength Rstar ε g ≤ R →
        |Real.log (∫ φ, Real.exp (rescaledField ε R f φ) ∂criticalLaw ε g) - Real.log (∫ y, Real.exp y ∂scalingLaw₁ ε f)| ≤
          K a * lateError c₁ Rstar ε g R) ∧
      ∀ x : Site, lateLength Rstar ε g ≤ siteNorm x →
        |twoPoint (criticalLaw ε g) x / greenKernel ε x - amplitude ε| ≤
          C * (lateError c₁ Rstar ε g (siteNorm x) * (1 + Real.log (1 / lateError c₁ Rstar ε g (siteNorm x))) ^ 10)) ∧
    (∀ (k : ℕ) (f : Fin k → Space → ℝ), (∀ i, IsCc (f i)) →
      (∀ v : Space, scalingLaw ε (fun i x => f i (x - v)) = scalingLaw ε f) ∧
      (∀ T : Space ≃ₗᵢ[ℝ] Space, scalingLaw ε (fun i x => f i (T x)) = scalingLaw ε f) ∧
      ∀ s : ℝ, 0 < s → scalingLaw ε (fun i => dilateTest ε s (f i)) = scalingLaw ε f) ∧
    (¬ ∀ f : Space → ℝ, IsCc f → ∃ (m : ℝ) (v : ℝ≥0), scalingLaw₁ ε f = gaussianReal m v) ∧
    ∀ f q : Space → ℝ, IsCc f → IsCc q →
      Integrable (fun z : Space × Space => f z.1 * rieszKernel ε (z.1 - z.2) * q z.2) ∧
      ∫ y, y 0 * y 1 ∂scalingLaw ε ![f, q] = amplitude ε * rieszForm ε f q

end Phi44Eps
