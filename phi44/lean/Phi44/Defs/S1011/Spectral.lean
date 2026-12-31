module

public import Phi44.Defs.P1.Critical
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The spectral density of the critical field (paper, Section 10.1)

Paper `paper/phi44.tex`, lines 3042–3046 and Theorem 9.4 (v) (line 2867).

* `IsCriticalSpectralDensity g Ĝ`: `Ĝ` is a version of "the function `Ĝ` of Theorem 9.4, extended `2π`-periodically"
  (line 3042): `Ĝ` is integrable on `[-π, π]⁴`, `2π`-periodic in each coordinate, and
  `G(x) = (2π)^{-4} ∫_{[-π,π]⁴} e^{ip·x} Ĝ(p) dp` for every site `x` (Theorem 9.4 (v), line 2867). Fourier coefficients
  determine an integrable function almost everywhere, so any two such `Ĝ` agree almost everywhere; every statement
  of Section 10 about `Ĝ` is an almost-everywhere statement and is quantified over all versions. Existence (and
  `c/ω ≤ Ĝ ≤ 1/ω`) is Theorem 9.4 (v), stated by the Section 9 architect.
* The level `i(p)` of a momentum (line 3046) is `momentumLevel b (euclidNorm p)` (`S8b/Defs/Waves.lean`).
-/

@[expose] public noncomputable section

open MeasureTheory

namespace Phi44

/-- The unit vector `e_k` of `ℝ⁴`. -/
def momentumUnit (k : Fin 4) : Fin 4 → ℝ := Pi.single k 1

/-- `Ĝ` is a version of the spectral density of the critical field (paper, line 3042 and Theorem 9.4 (v), line 2867):
integrable on `[-π, π]⁴`, `2π`-periodic in every coordinate, and with the Fourier coefficients
`G(x) = (2π)^{-4} ∫_{[-π,π]⁴} e^{ip·x} Ĝ(p) dp`. -/
def IsCriticalSpectralDensity (g : ℝ) (Ghat : (Fin 4 → ℝ) → ℝ) : Prop :=
  IntegrableOn Ghat brillouinZone ∧
    (∀ (k : Fin 4) (p : Fin 4 → ℝ), Ghat (p + (2 * Real.pi) • momentumUnit k) = Ghat p) ∧
    ∀ x : Site, ((twoPoint g x : ℝ) : ℂ) =
      ((2 * Real.pi)⁻¹ ^ 4 : ℝ) * ∫ p in brillouinZone,
        Complex.exp (Complex.I * (momentumDot p x : ℂ)) * (Ghat p : ℂ)

end Phi44
