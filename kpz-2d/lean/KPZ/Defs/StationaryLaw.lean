module

public import KPZ.Defs.Flow
public import Mathlib.Probability.Independence.Basic

/-!
# Stationary laws modulo constants and the stationary solution on `ℝ`

Formalizes Section 2 ("We denote by `μ` the stationary law of `H` modulo
constants. Unless we say otherwise, `H_0` is the representative of mean zero of a field with law
`μ`, the full height is evolved from it"), Proposition 5.1 ("Its
stationary law `μ` modulo constants exists, is unique"), Section 7.1 and
Step 1 of the proof of Theorem 11.1 (the stationary solution on all of `ℝ`).

A stationary law is a probability measure on heights carried by the periodic heights of mean zero
(`center`), characterised by `IsStationaryLaw`. There is no definition of "the" stationary law by
choice: statements say `∀ μ, IsStationaryLaw η d v l μ → …`, and quantities that depend on the law
take `μ` as an argument. That there is exactly one stationary law for `0 < d ≤ l < ∞`, `0 ≤ v` is
the background statement `StationaryLaw` (`Statements/Foundations/Stationary.lean`).

A stationary solution on `ℝ` (`IsStationarySolution`) solves (2.2) from every time `-n`
(`IsKPZSolution`, so its paths are continuous), and its centred height has a stationary law at
every time; existence and uniqueness (almost surely at all times at once) is the background
statement `StationarySolution`.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ

variable (η : Mollifier) (d v : ℝ)

/-- `μ` is a stationary law of (2.2) on `𝕋_l` modulo constants.

Section 2; Proposition 5.1. `μ` is a probability measure carried by the
`l`-periodic heights of mean zero, and for every probability space `(Ω, P)`, every regular white
noise `ξ` on it and every random height `H₀` of law `μ` independent of the noise at times `≥ 0`,
the centred height `H_t - ⟨H_t⟩`, `H_t = flow 0 t H₀`, has law `μ` for every `t > 0`.
For `0 < d ≤ l < ∞`, `0 ≤ v` there is exactly one (`StationaryLaw`). Used for finite `l`. -/
def IsStationaryLaw (l : ℝ≥0∞) (μ : Measure Height) : Prop :=
  IsProbabilityMeasure μ ∧ (∀ᵐ h : Height ∂μ, IsPeriodic l h ∧ cellMean l h = 0) ∧
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
  ∀ H₀ : Ω → Height, Measurable H₀ → P.map H₀ = μ →
    Indep (MeasurableSpace.comap H₀ inferInstance) (noiseSigma ξ (Set.Ici 0 ×ˢ Set.univ)) P →
  ∀ t : ℝ, 0 < t → P.map (fun ω => center l (flow η d v ξ 0 t (H₀ ω) ω)) = μ

/-- `H` is a stationary solution of (2.2) on all of `ℝ` with the noise `ξ` under `P`,
normalised by `⟨H_0⟩ = 0`.

Section 7.1: "We use a solution `H` of (2.2) on `ℝ`, stationary modulo constants. Thus
`φ_t = H_t - ⟨H_t⟩` has law `μ` and is independent of the noise increments after `t`. ...
Integrating the spatial average of (2.2) recovers the mean with `⟨H_0⟩ = 0`";
see also Step 1 of the proof of Theorem 11.1 and Section 3.2.

Fields: each `H_t` is a random height; `H` solves (2.2) on `[-n, ∞)` for every `n ∈ ℕ`
(`IsKPZSolution`: continuous in time, `C²` in space, the integrated equation); the
centred height `H_t - ⟨H_t⟩` has a stationary law (`IsStationaryLaw`) at every time and agrees
almost surely with a function of the noise at times `≤ t`; for `s < t`, `H_t` is the flow of
`H_s` almost surely; `⟨H_0⟩ = 0` almost surely.

Differences of form: "has law `μ`" is "has a stationary law" (no law is chosen; by
`StationaryLaw` there is only one, so it is the same law at all times); "independent of the noise
increments after `t`" (see also Step 4 of the proof of Theorem 11.1) is replaced by the stronger
"almost surely a function of the noise before `t`", which the construction by pullback gives.
Existence on every space with a regular white noise and uniqueness: `StationarySolution`. -/
structure IsStationarySolution {l : ℝ≥0∞} {Ω : Type*} [MeasurableSpace Ω]
    (ξ : NoiseSpace l → Ω → ℝ) (P : Measure Ω) (H : ℝ → Ω → Height) : Prop where
  /-- Each `H_t` is a random variable. -/
  measurable : ∀ t, Measurable (H t)
  /-- `H` solves (2.2) from every time `-n`. -/
  solves : ∀ n : ℕ, IsKPZSolution η d v ξ P (-(n : ℝ)) (H (-(n : ℝ))) H
  /-- The centred height has a stationary law at every time. -/
  law : ∀ t, IsStationaryLaw η d v l (P.map fun ω => center l (H t ω))
  /-- The centred height at time `t` is almost surely a function of the noise at times `≤ t`. -/
  past : ∀ t, ∃ φ : Ω → Height,
    Measurable[noiseSigma ξ (Set.Iic t ×ˢ Set.univ)] φ ∧ (fun ω => center l (H t ω)) =ᵐ[P] φ
  /-- The flow carries `H_s` to `H_t`. -/
  flow : ∀ s t, s < t → ∀ᵐ ω ∂P, H t ω = KPZ.flow η d v ξ s t (H s ω) ω
  /-- `⟨H_0⟩ = 0`. -/
  normalised : ∀ᵐ ω ∂P, cellMean l (H 0 ω) = 0

end KPZ
