module

public import Phi44Eps.Defs.P1a.Scaling

/-! # Theorem C: the fixed point (paper `paper/phi44eps.tex`, lines 289–298) -/

@[expose] public section

open scoped ENNReal

namespace Phi44Eps

/-- **Theorem C** (`t.fixed`, line 289). "For `0 < ε < ε_*` there are `ϖ = ε + O(ε²)` and a functional `W_*` on `C²_c(ℝ³)` such that the following holds with
`𝓔_R := ε²(R/R_g)^{-ϖ}`. For every `0 < g ≤ ∞`, every `f ∈ C²_c(ℝ³)` and every `R ≥ R_g`, the critical field satisfies `|W_R(f) - W_*(f)| ≤ C_f 𝓔_R`. The constant `C_f` depends only on
the support and the `C²` norm of `f`. The functional `W_*` is invariant under translations and orthogonal transformations of `ℝ³`, and it is not quadratic."

Differences of form.
* The thresholds as in Theorem A.
* `ϖ = ε - c₁ε²` with a constant `c₁` (line 3494), for every sufficiently large `c₁`; `0 < ϖ` is asserted. A larger `c₁` gives a larger `𝓔_R`.
* `W_*` is the limit `fixedW ε` of `W_R` for the coupling `g = 1`. The bound, with `ϖ > 0`, says that `W_R(f)` converges to it for every coupling.
* `C_f` is `K a` for every `f` with support in the ball of radius `a` and `C²` norm at most `a`; the function `K` does not depend on `ε`, `g`, `f`, `R`.
* "Quadratic" is: `W_*(f) = B(f,f)` on `C²_c(ℝ³)` for a bilinear form `B`. (A bilinear form on this subspace extends to all functions, so `B` may be defined on them.) -/
def FixedPoint.Stmt : Prop :=
  ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ Rstar : ℝ, R₀ ≤ Rstar →
  ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c₁ : ℝ, c₀ ≤ c₁ →
  ∃ (ε₀ : ℝ) (K : ℝ → ℝ), 0 < ε₀ ∧
  ∀ ε : ℝ, 0 < ε → ε < ε₀ →
    0 < rateExp c₁ ε ∧
    (∀ g : ℝ≥0∞, 0 < g →
      CriticalObjectsWellDefined ε g ∧
      ∀ (a : ℝ) (f : Space → ℝ), IsC2Test a f → ∀ R : ℝ, lateLength Rstar ε g ≤ R →
        |runningW ε g (criticalMass ε g) R f - fixedW ε f| ≤ K a * lateError c₁ Rstar ε g R) ∧
    (∀ f : Space → ℝ, IsC2c f → ∀ v : Space, fixedW ε (fun x => f (x - v)) = fixedW ε f) ∧
    (∀ f : Space → ℝ, IsC2c f → ∀ T : Space ≃ₗᵢ[ℝ] Space, fixedW ε (fun x => f (T x)) = fixedW ε f) ∧
    ¬ ∃ B : (Space → ℝ) →ₗ[ℝ] (Space → ℝ) →ₗ[ℝ] ℝ, ∀ f : Space → ℝ, IsC2c f → fixedW ε f = B f f

end Phi44Eps
