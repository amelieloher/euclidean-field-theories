module

public import Phi44Eps.Defs.P1a.Critical
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-! # Theorem A: critical point and running coupling (paper `paper/phi44eps.tex`, lines 249–261) -/

@[expose] public section

open Filter
open scoped ENNReal Topology

namespace Phi44Eps

/-- **Theorem A** (`t.critical`, line 249). "There are absolute constants `ε_* > 0` and `R_*` such that the following holds for `0 < ε < ε_*` and `0 < g ≤ ∞`. The critical mass
`λ_c` is finite, and `χ(λ) → ∞` as `λ ↓ λ_c`. For the Ising model this means that `0 < b_c < ∞`, and that `χ → ∞` as `b ↑ b_c`. For the critical field and every `R ≥ R_*`,
`1 ≤ y_R ≤ 1 + C g_R` and `R ∂_R g_R = ε g_R - β_R g_R² + O(g_R³)` with numbers `β_R` that satisfy `c ≤ β_R ≤ C`, and `g_R ≤ C(ε + (1 + log(R/R_*))⁻¹)`. For every `R ≥ R_g`,
`β_R = 9/(2π²) + O(ε)` and `g_R = (2π²/9) ε + O(ε²)`."

Differences of form.
* The thresholds: the statement holds for every sufficiently large `R_*`, and then for every sufficiently small `ε_*`. The constants `c, C` may depend on the choice of `R_*`
  (line 4788) and on nothing else.
* `g = ⊤` is the Ising model with `b = -λ`; so `b_c = -λ_c > 0`, and `λ ↓ λ_c` is `b ↑ b_c`.
* "`λ_c` is finite" is, in `CriticalObjectsWellDefined`: the set of masses with `χ(λ) < ∞` is nonempty and bounded below, and `χ(λ) < ∞ ↔ λ_c < λ` for its infimum `λ_c = criticalMass ε g` (for `g = ⊤` at the masses `λ < 0`).
* `β_R` is the number `runningBeta` of (e.flow.beta), line 2022, which the later proofs use (stronger than the existence of such numbers).
* `R ∂_R g_R`: the differentiability is asserted. -/
def CriticalPoint.Stmt : Prop :=
  ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ Rstar : ℝ, R₀ ≤ Rstar →
  ∃ c C ε₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < ε₀ ∧
  ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ g : ℝ≥0∞, 0 < g →
    CriticalObjectsWellDefined ε g ∧
    Tendsto (fun lam => susceptibility ε g lam 0) (𝓝[>] criticalMass ε g) (𝓝 ⊤) ∧
    (g = ⊤ → criticalMass ε g < 0) ∧
    (∀ R : ℝ, Rstar ≤ R →
      1 ≤ runningMass ε g (criticalMass ε g) R ∧
      runningMass ε g (criticalMass ε g) R ≤ 1 + C * runningCoupling ε g (criticalMass ε g) R ∧
      DifferentiableAt ℝ (runningCoupling ε g (criticalMass ε g)) R ∧
      |R * deriv (runningCoupling ε g (criticalMass ε g)) R -
          (ε * runningCoupling ε g (criticalMass ε g) R -
            runningBeta ε g (criticalMass ε g) R * runningCoupling ε g (criticalMass ε g) R ^ 2)| ≤
        C * runningCoupling ε g (criticalMass ε g) R ^ 3 ∧
      c ≤ runningBeta ε g (criticalMass ε g) R ∧ runningBeta ε g (criticalMass ε g) R ≤ C ∧
      runningCoupling ε g (criticalMass ε g) R ≤ C * (ε + (1 + Real.log (R / Rstar))⁻¹)) ∧
    ∀ R : ℝ, lateLength Rstar ε g ≤ R →
      |runningBeta ε g (criticalMass ε g) R - 9 / (2 * Real.pi ^ 2)| ≤ C * ε ∧
      |runningCoupling ε g (criticalMass ε g) R - 2 * Real.pi ^ 2 / 9 * ε| ≤ C * ε ^ 2

end Phi44Eps
