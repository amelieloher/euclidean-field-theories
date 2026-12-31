module

public import KPZ.Defs.Observation.Weak
public import KPZ.Defs.Strong.Units

/-!
# Paper 2, Corollary 1.3: the coupling at all scales

Source: `paper-strong/sections/01-introduction.tex:179–187` (`c.allscales`); proof at
`paper-strong/sections/07-measurements.tex:688–710`. The measurements are those of Definition 1.2
(paper 1's Definition 1.1); see the module docstring of `KPZ.Statements.Strong.Measurements`.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.Strong

/-- **Corollary 1.3 of paper 2** (The coupling at all scales).

`paper-strong/sections/01-introduction.tex:181–187`: "For every `V > 0` there is `C < ∞`,
depending only on `V` and `ρ`, such that for `0 < v ≤ V` and `R ≥ ε`
`|1/g_R − (1/v − (2π)⁻¹ log(R/ε))_+| ≤ C`, provided that `L ≥ CR` if `R ≤ R_*`, and
`L ≥ C R_* 𝓇((R/R_*)²)` if `R ≥ R_*`." The statement is in the original units
(`01-introduction.tex:179`: "We return to the original units for the statement").

Lean form: `ρ = η ∗ η`; `C` is chosen after `η` and `V`, before the noises and `v, ε, R, L`
(`C < ∞` is written `1 ≤ C`). `ε > 0` is the cutoff in the original units and
`R_* = ε e^{2π/v}` is `starRadius v ε`. At the radius `R` the measurements use the cutoff `ε/R` and
the side `l = L/R`, for every stationary law `μ` with these parameters and every regular white noise
`ξl` on that torus; `g_R = Q_R/N_R³` is `KPZ.Weak.measuredCoupling` (single observation time `R²`).
`𝓇(T) = √(T A(T))` with `A = size` (Definition 1.1, in units of `R_*`), computed with an arbitrary
white noise `ξ` on the plane. Added conclusion (not in print): `g_R > 0`, so that `1/g_R` is the
inverse of the paper and not Lean's `0⁻¹ = 0`. -/
def AllScales.Stmt : Prop :=
  ∀ (η : Mollifier) (V : ℝ), 0 < V → ∃ C : ℝ, 1 ≤ C ∧
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : NoiseSpace ⊤ → Ω → ℝ), IsWhiteNoise ⊤ ξ P →
  ∀ (l : ℝ≥0∞) (Ωl : Type) [MeasurableSpace Ωl] (Pl : Measure Ωl) [IsProbabilityMeasure Pl]
    (ξl : NoiseSpace l → Ωl → ℝ), IsRegularWhiteNoise l ξl Pl →
  ∀ (v ε R L : ℝ), 0 < v → v ≤ V → 0 < ε → ε ≤ R → l = ENNReal.ofReal (L / R) →
    let Rs := starRadius v ε
    (R ≤ Rs → C * R ≤ L) →
    (Rs ≤ R → C * Rs * Real.sqrt ((R / Rs) ^ 2 * size η v P ξ ((R / Rs) ^ 2)) ≤ L) →
    ∀ μ : Measure Height, IsStationaryLaw η (ε / R) v l μ →
    let g := Weak.measuredCoupling η (ε / R) v μ Pl ξl
    0 < g ∧ |g⁻¹ - max (1 / v - (2 * Real.pi)⁻¹ * Real.log (R / ε)) 0| ≤ C

end KPZ.Strong
