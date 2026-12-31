module

public import Phi44.Defs.P1b.Critical
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Asymptotics.Defs

/-!
# Proposition 1.3 (`p.ratio`, paper line 229): stiffness and mobility at length `R`
-/

@[expose] public section

open MeasureTheory Filter Asymptotics

namespace Phi44

/-- **Proposition 1.3** (`p.ratio`, paper line 229, "Stiffness and mobility at length `R`").

Paper: "Let `g` be sufficiently small. As `R → ∞`,
`ν(R) = ν_∞(1 − 1/(54 log R) + o(1/log R))` (e.nufinite) and `η(R) = η_∞(1 + log(4/3)/(9 log R) + o(1/log R))`
(e.etafinite)." Here `η(R)`, `ν(R)` are defined by (e.nuR) from the symbol `𝒜_R` of (e.AR) (lines 217–225) of the critical
dynamics.

Encoding and differences of form.
* `η(R) = dynMobilityAt φ P R = (R²𝒜_R(0))^{-1}` and `ν(R) = dynStiffnessAt φ P R`, the coefficient of `|p|²`
  (`Phi44.Defs.P1b.Dynamics`); `𝒜_R` is literally (e.AR), complex-valued as written (it is real by Lemma 13.8), so the
  asymptotics are stated in `ℂ`. That (e.nuR) holds with these coefficients is `Phi44.CriticalSymbolExpansion.Stmt`.
* The symbol is that of EVERY solution `φ` of e.langevin at `λ_c` from the critical field (`IsCriticalLangevin`); by
  Lemma 13.1 there is exactly one, and `𝒜_R` depends only on its law. Ruling 2(b): the statement asserts that one exists.
  Lemma 13.1 there is exactly one, and `𝒜_R` depends only on its law. The statement asserts that one exists.
  `SymbolWellDefined φ P R` (the integral, sum, inverse and limit defining `𝒜_R`, `η(R)`, `ν(R)` are the paper's).
* `ν(R) = ν_∞(1 − 1/(54 log R) + o(1/log R))` is written `ν(R) − ν_∞(1 − 1/(54 log R)) = o(1/log R)`, equivalent since
  `ν_∞` is a fixed number; the same for `η(R)` with `η_∞ = criticalMobility g` (the one object of Theorems D and E).
* "Let `g` be sufficiently small": `∃ g₀ > 0, ∀ g ∈ (0, g₀)`; the `o` is at fixed `g`. -/
def FiniteLengthStiffnessMobility.Stmt : Prop :=
  ∃ g₀ > (0 : ℝ), ∀ g ∈ Set.Ioo 0 g₀,
    CriticalObjectsWellDefined g ∧ 0 < criticalMobility g ∧
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (ξ : (ℝ × Site → ℝ) → Ω → ℝ) (φ : ℝ → Ω → Field),
      IsProbabilityMeasure P ∧ IsCriticalLangevin g ξ φ P) ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : (ℝ × Site → ℝ) → Ω → ℝ) (φ : ℝ → Ω → Field), IsCriticalLangevin g ξ φ P →
      (∀ R : ℝ, 0 < R → SymbolWellDefined φ P R) ∧
      (fun R : ℝ => dynStiffnessAt φ P R - (stiffness g : ℂ) * ((1 - 1 / (54 * Real.log R) : ℝ) : ℂ))
          =o[atTop] (fun R : ℝ => 1 / Real.log R) ∧
      (fun R : ℝ => dynMobilityAt φ P R -
          (criticalMobility g : ℂ) * ((1 + Real.log (4 / 3) / (9 * Real.log R) : ℝ) : ℂ))
          =o[atTop] (fun R : ℝ => 1 / Real.log R)

end Phi44
