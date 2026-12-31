module

public import Phi44.Defs.P1.Critical

/-!
# Theorem A (`t.two`, paper line 122): critical point and two-point function
-/

@[expose] public section

open MeasureTheory Real Filter
open scoped ENNReal Topology

namespace Phi44

/-- **Theorem A** (`t.two`, paper `phi44.tex` line 122, *Critical point and two-point function*).

Paper (lines 123–130): "For `g` sufficiently small there is `λ_c = λ_c(g)` such that the tempered Gibbs measure is unique for
`λ ≥ λ_c`, with `χ(λ) < ∞` if and only if `λ > λ_c`, and such that the spontaneous magnetisation is positive for `λ < λ_c`. There
is `ν_∞ = ν_∞(g)` such that at `λ_c`, as `|x| → ∞`,
`E[φ(0)φ(x)] = 1/(4π²ν_∞|x|²) (1 + 1/(54 log|x|) + O_g(log log|x| / log²|x|))`. As `g ↓ 0`,
`λ_c = −3g G₀(0) + O(g²)` and `ν_∞ = 1 + g/(48π²) + O(g²)`." Line 99: the spontaneous magnetisation is the mean of `φ(0)` in
the largest tempered Gibbs measure. Line 101: constants without a subscript do not depend on `g`.

Differences of form, with reasons.
* `λ_c` and `ν_∞` are the shared objects `criticalMass g = inf {λ : χ(λ) < ∞}` and
  `stiffness g = lim_{|x|→∞} (4π²|x|²E[φ(0)φ(x)])⁻¹` (rule 3: one object for Theorems A–E), not existentials. Equivalent: the
  clause `χ(λ) < ∞ ↔ λ > λ_c` determines `λ_c`, and (e.two) determines `ν_∞` as that limit (`criticalMass_eq_of_iff`,
  `stiffness_eq_of_tendsto`).
* The conclusion contains `CriticalObjectsWellDefined g` (the box specifications are probability measures, the
  free state exists at every mass, `χ < ∞ ↔ λ > λ_c`, the limit defining `ν_∞` exists and is positive, `1/ω` is integrable),
  so that no junk value of a literal formula enters. The clauses `χ < ∞ ↔ λ > λ_c` and `ν_∞ > 0` are repeated for reading.
* "Unique" is `∃!` among probability measures that are tempered DLR Gibbs measures at zero field; existence is part of it.
* "The spontaneous magnetisation is positive": the largest tempered Gibbs measure `γ⁺` is not a Lean object (ruling 2(b));
  the clause says that one exists and that `∫ φ(0) dγ > 0` for every largest tempered Gibbs measure `γ` (there is exactly one,
  `Phi44.PlusStateExistsUnique.Stmt`). If `φ(0)` were not integrable the integral would be `0`, so the clause asserts it.
* (e.two) is written as `|4π²ν_∞|x|² G(x) − 1 − 1/(54 log|x|)| ≤ C_g log log|x| / log²|x|` for `|x| ≥ R₀`, with `C_g, R₀`
  depending on `g`; this is the `O_g` of the paper.
* The `O(g²)` terms have one constant `C`, chosen before `g` (line 119).
  * "`g` sufficiently small": `∃ g₀ > 0, ∀ g ∈ (0, g₀]`. -/
def CriticalTwoPoint.Stmt : Prop :=
  ∃ g₀ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ g : ℝ, 0 < g → g ≤ g₀ →
    CriticalObjectsWellDefined g ∧
    (∀ lam : ℝ, criticalMass g ≤ lam → ∃! γ : Measure Field, IsTemperedGibbs g lam 0 γ) ∧
    (∀ lam : ℝ, susceptibility g lam < ⊤ ↔ criticalMass g < lam) ∧
    (∀ lam : ℝ, lam < criticalMass g →
      (∃ γ : Measure Field, IsLargestTemperedGibbs g lam γ) ∧
      ∀ γ : Measure Field, IsLargestTemperedGibbs g lam γ → 0 < ∫ φ, φ 0 ∂γ) ∧
    0 < stiffness g ∧
    (∃ Cg R₀ : ℝ, ∀ x : Site, R₀ ≤ siteNorm x →
      |4 * π ^ 2 * stiffness g * siteNorm x ^ 2 * twoPoint g x - (1 + 1 / (54 * log (siteNorm x)))| ≤
        Cg * log (log (siteNorm x)) / log (siteNorm x) ^ 2) ∧
    |criticalMass g - (-3 * g * latticeGreen 0)| ≤ C * g ^ 2 ∧
    |stiffness g - (1 + g / (48 * π ^ 2))| ≤ C * g ^ 2

end Phi44
