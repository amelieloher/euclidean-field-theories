module

public import KPZ.Defs.Observation.Weak
public import KPZ.Defs.Strong.Units
public import KPZ.Defs.Sec09b.OneInterval
public import KPZ.Statements.Window

/-!
# Paper 2, Section 7: the measurements at large radii and at radii of order one

Sources: `paper-strong/sections/07-measurements.tex:595–599` (Proposition 7.10, `p.strong`) and
`:622–629` (Lemma 7.11, `l.short`).

**The measurements.** Paper 2, Definition 1.2 (`d.measurements`,
`paper-strong/sections/01-introduction.tex:150–157`) is word for word paper 1, Definition 1.1
(`paper-weak/sections/01-introduction.tex:107–117`): the same `N_R`, `V_R`, `Q_R` at the single
observation time `R²`, and `g_R = Q_R / N_R³` without a factor `2π`. So the Lean measurements are those
of paper 1: `KPZ.spread`, `KPZ.Weak.pointVariance`, `KPZ.Weak.measuredNoise`,
`KPZ.Weak.measuredCoupling` (`Defs/Observation/Weak.lean`), the instance `ν = δ₁` of the measurements
at a law ν of observation times.

**Units.** As in the combined paper and its Lean, the measurements at the radius `R` are those of every
stationary law with the cutoff `ε/R` and the side `L/R` (the radius is the unit of length, the time
`R²` is one), for every regular white noise on that torus. Paper 2 takes `R_*` as the unit of length
(`02-setting.tex:5`), so that `ε = e^{-2π/v}` = `KPZ.Strong.starCutoff v`; `A` is `KPZ.Strong.size`
(Definition 1.1, on the plane, computed for any white noise; it does not depend on it), and
`𝓇(T) = √(T A(T))` (`01-introduction.tex:137`).
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.Strong

/-- **Proposition 7.10 of paper 2, under the two-sided window** (`p.strong`).

`paper-strong/sections/07-measurements.tex:595–599`: "There are `C` and `T_1 ≥ 2` such that for
`R ≥ 1` with `T = R² ≥ T_1`, and for `L ≥ C 𝓇(T)`, `N_R ≍ A(T)`, `V_R ≍ A(T)²`, `Q_R ≍ A(T)³`."

Lean form: the single-time version of `KPZ.LargeStrongRadiusMeasurements.Stmt` of the combined paper (the same
quantifiers and encoding, with `KPZ.Weak.pointVariance`, `KPZ.Weak.measuredNoise`). The parameters
`(d, v)` are any pair in the two-sided window (e.window) with constant `Cw ≥ 1`
(`02-setting.tex:8–10`) and the constants depend on `Cw` and `η` only; in units of `R_*` the pair
`(e^{-2π/v}, v)` is in the window with `Cw = max(V, 1)` (`KPZ.Strong.StarWindow.Stmt`), which gives the
printed statement (`KPZ.Strong.LargeRadii.Stmt`). The radius is `√T` in units where the cutoff is
`d`: the measurements use the cutoff `d/√T` and the side `l = L/√T`, so `L ≥ K 𝓇(T)` is
`K 𝓇(T) ≤ l √T`. `A` and `𝓇` are computed with a regular white noise on the plane at the cutoff `d`.
`≍` is written with one constant: each ratio lies in `[C⁻¹, C]`. -/
def LargeRadiiWindow.Stmt : Prop :=
  ∀ (η : Mollifier) (Cw : ℝ), 1 ≤ Cw → ∃ K C T₀ : ℝ, 8 ≤ K ∧ 1 ≤ C ∧ 2 ≤ T₀ ∧
  ∀ (l : ℝ≥0∞), l < ⊤ →
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
  ∀ (Ωl : Type) [MeasurableSpace Ωl] (Pl : Measure Ωl) [IsProbabilityMeasure Pl]
    (ξl : NoiseSpace l → Ωl → ℝ), IsRegularWhiteNoise l ξl Pl →
  ∀ (d v : ℝ), TwoSidedWindow Cw d v →
  ∀ T : ℝ, T₀ ≤ T → K * growthRadius η d v P ξ T ≤ l.toReal * Real.sqrt T →
    let A := twoEndedGrowthSize η d v P ξ T
    let d' := d / Real.sqrt T
    ∀ μ : Measure Height, IsStationaryLaw η d' v l μ →
    spread μ / A ∈ Set.Icc C⁻¹ C ∧
    Weak.pointVariance η d' v μ Pl ξl / A ^ 2 ∈ Set.Icc C⁻¹ C ∧
    Weak.measuredNoise η d' v μ Pl ξl / A ^ 3 ∈ Set.Icc C⁻¹ C

/-- **Proposition 7.10 of paper 2** (`p.strong`, Large radii), in units of `R_*`.

`paper-strong/sections/07-measurements.tex:595–599`: "There are `C` and `T_1 ≥ 2` such that for
`R ≥ 1` with `T = R² ≥ T_1`, and for `L ≥ C 𝓇(T)`, `N_R ≍ A(T)`, `V_R ≍ A(T)²`, `Q_R ≍ A(T)³`."
Standing assumptions of paper 2 (`02-setting.tex:5`): `V > 0` fixed, `0 < v ≤ V`, units of `R_*`,
constants depending only on `V` and `ρ`.

Lean form: `ρ = η ∗ η`; the constants are chosen after `η` and `V`, before the noises and
`v, R, L`. The cutoff in units of `R_*` is `starCutoff v`; at the radius `R` the measurements use the
cutoff `starCutoff v / R` and the side `l = L/R` (see the module docstring). `A = size`, computed
with an arbitrary white noise `ξ` on the plane; `𝓇(T) = √(T A(T))`. `≍` is written with one
constant `C ≥ 1`: each ratio lies in `[C⁻¹, C]`; the same `C` serves as the constant in
`L ≥ C 𝓇(T)`. -/
def LargeRadii.Stmt : Prop :=
  ∀ (η : Mollifier) (V : ℝ), 0 < V → ∃ C T₁ : ℝ, 1 ≤ C ∧ 2 ≤ T₁ ∧
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : NoiseSpace ⊤ → Ω → ℝ), IsWhiteNoise ⊤ ξ P →
  ∀ (l : ℝ≥0∞) (Ωl : Type) [MeasurableSpace Ωl] (Pl : Measure Ωl) [IsProbabilityMeasure Pl]
    (ξl : NoiseSpace l → Ωl → ℝ), IsRegularWhiteNoise l ξl Pl →
  ∀ (v R L : ℝ), 0 < v → v ≤ V → 1 ≤ R → T₁ ≤ R ^ 2 → l = ENNReal.ofReal (L / R) →
    let A := size η v P ξ (R ^ 2)
    let d := starCutoff v / R
    C * Real.sqrt (R ^ 2 * A) ≤ L →
    ∀ μ : Measure Height, IsStationaryLaw η d v l μ →
    spread μ / A ∈ Set.Icc C⁻¹ C ∧
    Weak.pointVariance η d v μ Pl ξl / A ^ 2 ∈ Set.Icc C⁻¹ C ∧
    Weak.measuredNoise η d v μ Pl ξl / A ^ 3 ∈ Set.Icc C⁻¹ C

/-- **Lemma 7.11 of paper 2** (`l.short`, Radii of order one).

`paper-strong/sections/07-measurements.tex:622–629`: "Assume (e.window) with a constant `V' ≥ 1`,
and let `T_0 ≥ 1`. There are `C, c > 0`, depending only on `T_0`, `V'` and `ρ`, such that for
`1 ≤ R ≤ √T_0` and `L ≥ C`: `1 ≤ N_R ≤ C`, `c ≤ V_R ≤ C`, `c ≤ Q_R ≤ C`."

Lean form: (e.window) (`02-setting.tex:8–10`) for the pair `(ε, v)` in the current unit of length is
`TwoSidedWindow V' ε v`. The measurements at the radius `R` (in that unit) use the cutoff `ε/R`
and the side `l = L/R` (see the module docstring); they are those of every stationary law with these
parameters and every regular white noise on that torus. No planar noise enters. The constants are
chosen after `η, V', T₀`; `C ≥ 1`. -/
def RadiiOfOrderOne.Stmt : Prop :=
  ∀ (η : Mollifier) (V' T₀ : ℝ), 1 ≤ V' → 1 ≤ T₀ →
  ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧
  ∀ (l : ℝ≥0∞) (Ωl : Type) [MeasurableSpace Ωl] (Pl : Measure Ωl) [IsProbabilityMeasure Pl]
    (ξl : NoiseSpace l → Ωl → ℝ), IsRegularWhiteNoise l ξl Pl →
  ∀ (ε v : ℝ), TwoSidedWindow V' ε v →
  ∀ (R L : ℝ), 1 ≤ R → R ≤ Real.sqrt T₀ → l = ENNReal.ofReal (L / R) → C ≤ L →
    let d := ε / R
    ∀ μ : Measure Height, IsStationaryLaw η d v l μ →
    spread μ ∈ Set.Icc 1 C ∧
    Weak.pointVariance η d v μ Pl ξl ∈ Set.Icc c C ∧
    Weak.measuredNoise η d v μ Pl ξl ∈ Set.Icc c C

end KPZ.Strong
