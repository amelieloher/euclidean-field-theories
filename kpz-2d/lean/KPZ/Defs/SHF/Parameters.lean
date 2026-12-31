module

public import KPZ.Defs.Mollifier
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# The parameters of the critical window (SHF paper)

Source: `paper-shf/sections/01-introduction.tex:51-62` ((e.intro.Rstar), (e.intro.tsai),
(e.intro.Rtheta)), `02-setting.tex:78` (the length of the flow).

* `interactionLog η` is `I_ρ = ∬ ρ(x) ρ(x') log|x - x'| dx dx'` with `ρ = η * η`
  (`Mollifier.autocorr`; `η` is radial, so `η ⋆ η̌ = η * η`).
* `tuningConst η` is `c_ρ = 2(γ_E - log 2 + I_ρ)`, `thetaStar η` is `θ_* = -c_ρ`.
* `unitLength η θ` is `R_*(θ) = e^{(θ_* - θ)/2}`, the limit of the length `R_* = ε e^{2π/v}`
  (`lengthOf ε v`) in the window of parameter `θ`.
* `scatteringLength θ` is `R̄ = 2 e^{-γ_E} e^{-θ/2} = R_*(θ) e^{I_ρ}`.
* `refCutoff v` is `e^{-2π/v}`: the smoothing length of the equation in units of `R_*`
  (`02-setting.tex:59`), for which `R_* = 1`.
* `tsaiStrength η θ ε` is the strength `v` of Tsai's tuning (e.intro.tsai).
* `IsCriticalSequence η θ ε v`: the class `𝒮(θ)` of sequences `(ε_k, v_k)` with `ε_k → 0` and
  `ε_k e^{2π/v_k} → R_*(θ)`. It
  contains Tsai's tuning (`KPZ.SHF.TsaiInClass.Stmt`). Then `v_k → 0` automatically.
* `runningCoupling θ R` is `u_R = 2π / log(R̄/R)` of Theorem B (`01-introduction.tex:139`).

Departure from print: the paper fixes `(ε, v)` by (e.intro.tsai) when it names SHF(θ); every
result here that does not need Tsai's uniqueness is stated for the wider class `𝒮(θ)`, and for
limit points (`KPZ.Defs.SHF.LimitPoint`).
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Real

namespace KPZ.SHF

/-- `I_ρ = ∬ ρ(x) ρ(x') log|x - x'| dx dx'`, with `ρ = η * η` (e.intro.tsai). -/
def interactionLog (η : Mollifier) : ℝ :=
  ∫ x : Plane, ∫ x' : Plane, η.autocorr x * η.autocorr x' * Real.log ‖x - x'‖

/-- `c_ρ = 2(γ_E - log 2 + I_ρ)` (e.intro.tsai). -/
def tuningConst (η : Mollifier) : ℝ :=
  2 * (eulerMascheroniConstant - Real.log 2 + interactionLog η)

/-- `θ_* = -c_ρ` (e.intro.Rtheta), the parameter of the flow in units of `R_*`. -/
def thetaStar (η : Mollifier) : ℝ := -tuningConst η

/-- `R_*(θ) = e^{(θ_* - θ)/2}` (e.intro.Rtheta). -/
def unitLength (η : Mollifier) (θ : ℝ) : ℝ := Real.exp ((thetaStar η - θ) / 2)

/-- The intrinsic length `R̄ = 2 e^{-γ_E} e^{-θ/2}` (`01-introduction.tex:62`). -/
def scatteringLength (θ : ℝ) : ℝ :=
  2 * Real.exp (-eulerMascheroniConstant) * Real.exp (-θ / 2)

/-- The length `R_* = ε e^{2π/v}` of the equation with smoothing length `ε` and strength `v`
(e.intro.Rstar). -/
def lengthOf (ε v : ℝ) : ℝ := ε * Real.exp (2 * π / v)

/-- The smoothing length `e^{-2π/v}` of the equation in units of `R_*`
(`02-setting.tex:59`): `lengthOf (refCutoff v) v = 1`. -/
def refCutoff (v : ℝ) : ℝ := Real.exp (-(2 * π / v))

/-- Tsai's tuning (e.intro.tsai): `v = 2π/|log ε| + π(θ + c_ρ)/|log ε|²`. -/
def tsaiStrength (η : Mollifier) (θ ε : ℝ) : ℝ :=
  2 * π / |Real.log ε| + π * (θ + tuningConst η) / |Real.log ε| ^ 2

/-- The running coupling `u_R = 2π / log(R̄/R)` of Theorem B (`01-introduction.tex:139`),
for `R < R̄`. -/
def runningCoupling (θ R : ℝ) : ℝ := 2 * π / Real.log (scatteringLength θ / R)

/-- The class `𝒮(θ)` of critical sequences: smoothing lengths `ε_k → 0` and strengths `v_k > 0`
with `ε_k e^{2π/v_k} → R_*(θ)`. -/
structure IsCriticalSequence (η : Mollifier) (θ : ℝ) (ε v : ℕ → ℝ) : Prop where
  /-- The smoothing lengths are positive. -/
  eps_pos : ∀ k, 0 < ε k
  /-- The strengths are positive. -/
  v_pos : ∀ k, 0 < v k
  /-- The smoothing lengths tend to zero. -/
  tendsto_eps : Tendsto ε atTop (𝓝 0)
  /-- The length `R_*` of the `k`-th equation tends to `R_*(θ)`. -/
  tendsto_length : Tendsto (fun k => lengthOf (ε k) (v k)) atTop (𝓝 (unitLength η θ))

/-- Tsai's exact tuning (e.intro.tsai) along a sequence `ε_k → 0`, `ε_k ∈ (0, 1)`. -/
structure IsTsaiTuned (η : Mollifier) (θ : ℝ) (ε v : ℕ → ℝ) : Prop where
  /-- The smoothing lengths lie in `(0, 1)`. -/
  eps_mem : ∀ k, ε k ∈ Set.Ioo 0 1
  /-- The smoothing lengths tend to zero. -/
  tendsto_eps : Tendsto ε atTop (𝓝 0)
  /-- The strength is given by (e.intro.tsai). -/
  v_eq : ∀ k, v k = tsaiStrength η θ (ε k)

end KPZ.SHF
