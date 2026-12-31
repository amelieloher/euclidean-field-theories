module

public import Phi44.Defs.P1.Critical

/-!
# Proposition 1.1 (`p.chi`, paper line 137): susceptibility
-/

@[expose] public section

open MeasureTheory Real Filter
open scoped ENNReal Topology

namespace Phi44

/-- For the critical law at the coupling `g`: the conditions that make the literal formulas
`specification`, `freeState`, `susceptibility`, `criticalMass` and `criticalLaw` the paper's objects, and nothing more. Asserted
by the statements that read these objects but neither the stiffness `ν_∞` nor the Green function `G₀` (Proposition 1.1,
Theorem E); those reading `ν_∞` or `G₀` assert `CriticalObjectsWellDefined g`. Every field is the conclusion of a background
statement of `Phi44.Statements.Foundations.P1.Gibbs` at the given `g` (`SpecificationIsProbability.Stmt`, `FreeStateExists.Stmt`,
`FreeStateCorrelationsNonnegative.Stmt`) or of Theorem A (`χ(λ) < ∞ ↔ λ > λ_c`). -/
structure CriticalLawWellDefined (g : ℝ) : Prop where
  /-- The Gibbs measures in finite sets are probability measures (finite positive normaliser, line 2703). -/
  specification_isProbability : ∀ (lam h : ℝ) (U : Finset Site) (η : Field),
    IsProbabilityMeasure (specification g lam h U η)
  /-- The box Gibbs measures converge weakly, so `freeState g λ` (a `limUnder`) is their limit. -/
  freeState_tendsto : ∀ lam : ℝ, ∃ ν : FiniteMeasure Field, Tendsto (boxGibbsFinite g lam) atTop (𝓝 ν)
  /-- The free state is a probability measure, the limit of the box Gibbs measures locally with all moments (line 113). -/
  isFreeState : ∀ lam : ℝ, IsFreeState g lam (freeState g lam)
  /-- The correlations of the free state are nonnegative, so `ENNReal.ofReal` in `susceptibility` clips nothing. -/
  freeState_correlations_nonnegative : ∀ (lam : ℝ) (x : Site), 0 ≤ ∫ φ, φ 0 * φ x ∂freeState g lam
  /-- `χ(λ) < ∞ ↔ λ > λ_c` (so `criticalMass g` is the infimum of the nonempty, bounded below set `(λ_c, ∞)`). -/
  susceptibility_lt_top_iff : ∀ lam : ℝ, susceptibility g lam < ⊤ ↔ criticalMass g < lam

/-- Under `CriticalLawWellDefined g`, the critical law is a probability measure. -/
theorem CriticalLawWellDefined.isProbabilityMeasure_criticalLaw {g : ℝ} (h : CriticalLawWellDefined g) :
    IsProbabilityMeasure (criticalLaw g) :=
  (h.isFreeState _).1

/-- **Proposition 1.1** (`p.chi`, paper `phi44.tex` line 137, *Susceptibility*).

Paper: "For `g` sufficiently small there is a constant `c_g` such that
`χ(λ) = (c_g + o(1)) |log(λ − λ_c)|^{1/3} / (λ − λ_c)` as `λ ↓ λ_c`. The constant satisfies
`c_g = (9g/(16π²))^{1/3} (1 + O(g))` as `g ↓ 0`."

Differences of form, with reasons.
* `χ` is `susceptibility g` (in `ℝ≥0∞`) and `λ_c` is `criticalMass g`, the shared objects of Theorem A. The
  conclusion contains `CriticalLawWellDefined g` (the free state exists at every mass as the weak limit, its correlations are
  nonnegative, `χ < ∞ ↔ λ > λ_c`), so neither the `limUnder` of the free state, nor the clipping in `χ`, nor the `sInf` of
  `λ_c` takes a junk value. The stiffness and Green-function conditions of `CriticalObjectsWellDefined` are not asserted: the
  proposition and its proof (lines 2980–3035) do not read them.
* The asymptotic is: `χ(λ)` is finite for `λ` near `λ_c` on the right, and `χ(λ)(λ − λ_c)/|log(λ − λ_c)|^{1/3} → c_g` as
  `λ → λ_c⁺` (`𝓝[>] λ_c`). This is the paper's `(c_g + o(1))` (`|log(λ − λ_c)| > 0` near `λ_c`).
* `c_g = (9g/(16π²))^{1/3}(1 + O(g))` is `|c_g − a| ≤ C g a` with `a = (9g/(16π²))^{1/3}` and `C` chosen before `g` (line 119).
-/
def SusceptibilityAsymptotics.Stmt : Prop :=
  ∃ g₀ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ g : ℝ, 0 < g → g ≤ g₀ →
    CriticalLawWellDefined g ∧ ∃ cg : ℝ,
      |cg - (9 * g / (16 * π ^ 2)) ^ (1 / 3 : ℝ)| ≤ C * g * (9 * g / (16 * π ^ 2)) ^ (1 / 3 : ℝ) ∧
      (∀ᶠ lam in 𝓝[>] criticalMass g, susceptibility g lam ≠ ⊤) ∧
      Tendsto (fun lam => (susceptibility g lam).toReal * (lam - criticalMass g) /
          |log (lam - criticalMass g)| ^ (1 / 3 : ℝ))
        (𝓝[>] criticalMass g) (𝓝 cg)

end Phi44
