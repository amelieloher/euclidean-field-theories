module

public import KPZ.Defs.SHF.Flows

/-!
# Operations on measures: the join `ν •_ς ζ`, `F_b(ν, y)` and `m^y_b(ν; ·)` (SHF paper)

Source: `paper-shf/sections/01-introduction.tex:75-88` ((e.intro.F), (e.intro.bul)),
`04-stationary.tex:29` (vague convergence in probability).

* `heatJoin ν ς ζ` is `(ν •_ς ζ)(dy) = ∬ ν(dx) p_ς(x' - x) ζ(dx', dy)` (e.intro.bul), for a
  measure `ν` on `ℝ²` and a measure `ζ` on `ℝ² × ℝ²`. (Named `heatJoin` because the names
  `Junction*` are used elsewhere.)
* `heatMass b ν y = ∫ p_b(y - x) ν(dx)` in `[0, ∞]`, and `measureHeight b ν y = F_b(ν, y)`, its
  logarithm (of `toReal`: the statements assume or prove `0 < heatMass < ∞`).
* `measureMaximiser b ν y = m^y_b(ν; dx) = p_b(y - x) ν(dx) / ∫ p_b(y - x') ν(dx')`.
* `measurePairing ν g = ν(g) = ∫ g dν` for `g ∈ C_c(ℝ², ℝ)`.
* `VagueTendstoInProbability`: `ν_ς → ν` vaguely in probability: `ν_ς(g) → ν(g)` in probability
  for every `g ∈ C_c(ℝ², ℝ)` (`04-stationary.tex:29`).
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal CompactlySupported

namespace KPZ.SHF

/-- The join `(ν •_ς ζ)(dy) = ∬ ν(dx) p_ς(x' - x) ζ(dx', dy)` of (e.intro.bul). -/
def heatJoin (ν : Measure Plane) (ς : ℝ) (ζ : Measure (Plane × Plane)) : Measure Plane :=
  (ζ.withDensity fun z => ∫⁻ x, ENNReal.ofReal (heatKernel ς (z.1 - x)) ∂ν).map Prod.snd

/-- `∫ p_b(y - x) ν(dx)`, in `[0, ∞]`. -/
def heatMass (b : ℝ) (ν : Measure Plane) (y : Plane) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (heatKernel b (y - x)) ∂ν

/-- The smoothed logarithm `F_b(ν, y) = log ∫ p_b(y - x) ν(dx)` of (e.intro.F). -/
def measureHeight (b : ℝ) (ν : Measure Plane) (y : Plane) : ℝ :=
  Real.log (heatMass b ν y).toReal

/-- The measure `m^y_b(ν; dx) = p_b(y - x) ν(dx) / ∫ p_b(y - x') ν(dx')` of (e.intro.F). -/
def measureMaximiser (b : ℝ) (ν : Measure Plane) (y : Plane) : Measure Plane :=
  (heatMass b ν y)⁻¹ • ν.withDensity fun x => ENNReal.ofReal (heatKernel b (y - x))

/-- The pairing `ν(g) = ∫ g dν` with a compactly supported continuous test. -/
def measurePairing (ν : Measure Plane) (g : C_c(Plane, ℝ)) : ℝ := ∫ x, g x ∂ν

/-- Random measures `ν_ς` converge to `ν` vaguely in probability along the filter `F`:
`ν_ς(g) → ν(g)` in probability for every compactly supported continuous `g`. -/
def VagueTendstoInProbability {ι Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ν : ι → Ω → Measure Plane) (F : Filter ι) (μ : Ω → Measure Plane) : Prop :=
  ∀ g : C_c(Plane, ℝ),
    TendstoInMeasure P (fun i ω => measurePairing (ν i ω) g) F (fun ω => measurePairing (μ ω) g)

/-- The measure recentred at `z`: the image of `ν` under `x ↦ x - z` (the point `z` becomes the
origin; `translate τ z` does the same to a flow). -/
def recenter (z : Plane) (ν : Measure Plane) : Measure Plane :=
  ν.map fun x => x - z

end KPZ.SHF
