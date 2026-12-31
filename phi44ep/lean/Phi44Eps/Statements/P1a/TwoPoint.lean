module

public import Phi44Eps.Defs.P1a.Critical

/-! # Theorem B: two-point function and block spins (paper `paper/phi44eps.tex`, lines 269–281) -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace Phi44Eps

/-- **Theorem B** (`t.twopoint`, line 269). "Let `0 < ε < ε_*` and `0 < g ≤ ∞`. For the critical field and `|x| ≥ R_*`, with the running coupling `g_{|x|}` at the length `|x|`,
`|x|^{3-α} |E[φ(0)φ(x)] - A⁻¹(x)| ≤ C(g_{|x|} + (|x|/R_*)^{-c})`. Let `S_R := R^{-(3+α)/2} ∑_{|x|_∞ ≤ R/2} φ(x)` be the normalised sum over a cube of side `R`. For `R ≥ C R_*`,
`c ≤ E[S_R²] ≤ C` and `c g_R ≤ 3 E[S_R²]² - E[S_R⁴] ≤ C g_R`."

Differences of form: the thresholds `R_*`, `ε_*` and the constants are quantified as in Theorem A; one pair `c, C` serves for all bounds. -/
def CriticalTwoPoint.Stmt : Prop :=
  ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ Rstar : ℝ, R₀ ≤ Rstar →
  ∃ c C ε₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < ε₀ ∧
  ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ g : ℝ≥0∞, 0 < g →
    CriticalObjectsWellDefined ε g ∧
    (∀ x : Site, Rstar ≤ siteNorm x →
      siteNorm x ^ (3 - alphaExp ε) * |twoPoint (criticalLaw ε g) x - greenKernel ε x| ≤
        C * (runningCoupling ε g (criticalMass ε g) (siteNorm x) + (siteNorm x / Rstar) ^ (-c))) ∧
    ∀ R : ℝ, C * Rstar ≤ R →
      c ≤ ∫ φ, blockSpin ε R φ ^ 2 ∂criticalLaw ε g ∧ ∫ φ, blockSpin ε R φ ^ 2 ∂criticalLaw ε g ≤ C ∧
      c * runningCoupling ε g (criticalMass ε g) R ≤
        3 * (∫ φ, blockSpin ε R φ ^ 2 ∂criticalLaw ε g) ^ 2 - ∫ φ, blockSpin ε R φ ^ 4 ∂criticalLaw ε g ∧
      3 * (∫ φ, blockSpin ε R φ ^ 2 ∂criticalLaw ε g) ^ 2 - ∫ φ, blockSpin ε R φ ^ 4 ∂criticalLaw ε g ≤
        C * runningCoupling ε g (criticalMass ε g) R

end Phi44Eps
