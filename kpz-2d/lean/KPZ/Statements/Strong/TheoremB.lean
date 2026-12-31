module

public import KPZ.Defs.Observation.Weak
public import KPZ.Defs.Strong.Units

/-!
# Paper 2, Theorem B: the measurements at strong coupling, in units of `R_*`

Source: `paper-strong/sections/01-introduction.tex:161–167` (`t.B`). The measurements are those of
Definition 1.2 (`01-introduction.tex:150–157`), which is paper 1's Definition 1.1; see the module
docstring of `KPZ.Statements.Strong.Measurements` for the encoding.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.Strong

/-- **Theorem B of paper 2** (The measurements at strong coupling).

`paper-strong/sections/01-introduction.tex:161–167`: "For every `V > 0` there is `C < ∞`, depending
only on `V` and `ρ`, such that for `0 < v ≤ V`, `R ≥ 1` and `L ≥ C 𝓇(R²)` the four numbers
`N_R/A(R²)`, `V_R/A(R²)²`, `Q_R/A(R²)³`, `g_R` lie between `C⁻¹` and `C`."
Units of `R_*` (`01-introduction.tex:77–80`, `02-setting.tex:5`): `ε = e^{-2π/v}`.

Lean form: `ρ = η ∗ η`; `C` is chosen after `η` and `V`, before the noises and `v, R, L`
(`C < ∞` is written `1 ≤ C`). At the radius `R` the measurements use the cutoff
`starCutoff v / R` and the side `l = L/R`, for every stationary law `μ` with these parameters and
every regular white noise `ξl` on that torus (`N_R = spread μ`, `V_R`, `Q_R`, `g_R = Q_R/N_R³` are
`KPZ.Weak.pointVariance`, `KPZ.Weak.measuredNoise`, `KPZ.Weak.measuredCoupling`, observation at the
single time `R²`). `A = size` (Definition 1.1), computed with an arbitrary white noise `ξ` on the
plane on an arbitrary probability space; `𝓇(T) = √(T A(T))`. -/
def TheoremB.Stmt : Prop :=
  ∀ (η : Mollifier) (V : ℝ), 0 < V → ∃ C : ℝ, 1 ≤ C ∧
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : NoiseSpace ⊤ → Ω → ℝ), IsWhiteNoise ⊤ ξ P →
  ∀ (l : ℝ≥0∞) (Ωl : Type) [MeasurableSpace Ωl] (Pl : Measure Ωl) [IsProbabilityMeasure Pl]
    (ξl : NoiseSpace l → Ωl → ℝ), IsRegularWhiteNoise l ξl Pl →
  ∀ (v R L : ℝ), 0 < v → v ≤ V → 1 ≤ R → l = ENNReal.ofReal (L / R) →
    let A := size η v P ξ (R ^ 2)
    let d := starCutoff v / R
    C * Real.sqrt (R ^ 2 * A) ≤ L →
    ∀ μ : Measure Height, IsStationaryLaw η d v l μ →
    spread μ / A ∈ Set.Icc C⁻¹ C ∧
    Weak.pointVariance η d v μ Pl ξl / A ^ 2 ∈ Set.Icc C⁻¹ C ∧
    Weak.measuredNoise η d v μ Pl ξl / A ^ 3 ∈ Set.Icc C⁻¹ C ∧
    Weak.measuredCoupling η d v μ Pl ξl ∈ Set.Icc C⁻¹ C

end KPZ.Strong
