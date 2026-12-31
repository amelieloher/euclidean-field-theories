module

public import Phi44Eps.Defs.P1a.Thermodynamics
public import Mathlib.Analysis.Calculus.ContDiff.Defs

/-! # Theorem E: the critical exponents (paper `paper/phi44eps.tex`, lines 324–349) -/

@[expose] public section

open Filter
open scoped ENNReal Topology

namespace Phi44Eps

/-- **Theorem E** (`t.exponents`, line 330). "For `0 < ε < ε_*` there are `ν = (α - ε/3)⁻¹ + O(ε²)` and `M_* = (9/(2π²ε))^{1/3}(1 + O(ε^{1/6}))` such that, for every `0 < g < ∞`, as `t ↓ 0`,
`log χ(λ_c + t)/log(1/t) → αν`, `log p''(λ_c + t)/log(1/t) → 2 - 3ν`, `log M(λ_c - t)/log t → ((3-α)/2) ν`, and such that at `λ_c` the magnetisation `M(λ_c,h)` in a uniform field `h`
satisfies `h^{-(3-α)/(3+α)} M(λ_c,h) → M_*` as `h ↓ 0`. The same holds for the Ising model, with the same `ν` and `M_*`, if `λ_c + t` is replaced by `b_c - t`, `λ_c - t` by `b_c + t` and `λ_c` by `b_c`."

Differences of form.
* `g = ⊤` is the Ising model with `b = -λ`, so one statement covers both cases: `λ_c + t` is `b_c - t`, and `p''` is the second derivative in `b`.
* `ν` and `M_*` are the limits `exponentNu ε`, `isothermAmplitude ε` for the coupling `g = 1`; the statement says that all couplings have them.
* Asserted, so that the literal formulas are the paper's: the free states in the field `h > 0` exist; the limits `h ↓ 0` that define `M(λ)` exist; near `λ_c`, for `λ > λ_c`, the limit that defines the
  pressure exists and the pressure is twice continuously differentiable; and the three quantities under the logarithms are positive and finite for all small `t > 0` (`Real.log` has values for all numbers).
* No length occurs in the statement, so the constants are chosen before `ε` only. -/
def CriticalExponents.Stmt : Prop :=
  ∃ C ε₀ : ℝ, 0 < ε₀ ∧
  ∀ ε : ℝ, 0 < ε → ε < ε₀ →
    |exponentNu ε - (alphaExp ε - ε / 3)⁻¹| ≤ C * ε ^ 2 ∧
    |isothermAmplitude ε / (9 / (2 * Real.pi ^ 2 * ε)) ^ (1 / 3 : ℝ) - 1| ≤ C * ε ^ (1 / 6 : ℝ) ∧
    ∀ g : ℝ≥0∞, 0 < g →
      CriticalObjectsWellDefined ε g ∧
      (∀ lam h : ℝ, (g = ⊤ → lam < 0) → 0 < h → LatticeLawExists ε g lam 0 fun _ => h) ∧
      (∀ lam : ℝ, (g = ⊤ → lam < 0) → Tendsto (magnetisation ε g lam 0) (𝓝[>] 0) (𝓝 (spontMagnetisation ε g lam))) ∧
      (∀ᶠ t in 𝓝[>] (0 : ℝ), Tendsto (boxPressure ε g (criticalMass ε g + t) 0 0) atTop (𝓝 (pressure ε g (criticalMass ε g + t) 0 0)) ∧
        ContDiffAt ℝ 2 (fun l => pressure ε g l 0 0) (criticalMass ε g + t)) ∧
      (∀ᶠ t in 𝓝[>] (0 : ℝ), (g = ⊤ → criticalMass ε g + t < 0) ∧
        0 < susceptibility ε g (criticalMass ε g + t) 0 ∧ susceptibility ε g (criticalMass ε g + t) 0 < ⊤ ∧
        0 < specificHeat ε g (criticalMass ε g + t) ∧ 0 < spontMagnetisation ε g (criticalMass ε g - t)) ∧
      Tendsto (fun t : ℝ => Real.log (susceptibility ε g (criticalMass ε g + t) 0).toReal / Real.log (1 / t)) (𝓝[>] 0)
        (𝓝 (alphaExp ε * exponentNu ε)) ∧
      Tendsto (fun t : ℝ => Real.log (specificHeat ε g (criticalMass ε g + t)) / Real.log (1 / t)) (𝓝[>] 0) (𝓝 (2 - 3 * exponentNu ε)) ∧
      Tendsto (fun t : ℝ => Real.log (spontMagnetisation ε g (criticalMass ε g - t)) / Real.log t) (𝓝[>] 0)
        (𝓝 ((3 - alphaExp ε) / 2 * exponentNu ε)) ∧
      Tendsto (fun h : ℝ => h ^ (-((3 - alphaExp ε) / (3 + alphaExp ε))) * magnetisation ε g (criticalMass ε g) 0 h) (𝓝[>] 0)
        (𝓝 (isothermAmplitude ε))

end Phi44Eps
