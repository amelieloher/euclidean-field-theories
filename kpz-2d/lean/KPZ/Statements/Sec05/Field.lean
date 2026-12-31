module

public import KPZ.Defs.StationaryLaw

/-!
# Proposition 5.1: the flow, the stationary law, its moments and invariances

The proposition has five assertions. Three are stated here, separately:
* `FieldAtFixedParameters.partFlow`: existence, uniqueness and smoothness of the solution;
* `FieldAtFixedParameters.partLaw`: existence, uniqueness and invariances of `μ`;
* `FieldAtFixedParameters.partMoments`: the moments.

The last two assertions, the Helffer-Sjöstrand equation (2.4) and the formula (2.5) for the
conditional variance, are `FieldAtFixedParameters.partEquation` and
`FieldAtFixedParameters.partEnergy` in `KPZ/Statements/Sec05/HelfferSjostrand.lean`.

The first three follow from the background statements `FlowSolves`, `FlowBasic`, `FlowSmoothing`,
`StationaryLaw`, `StationaryInvariance`, `StationaryMoments` of `KPZ/Statements/Foundations`.

Used by: every statement about `μ` in Sections 5-7, 10, 11. The parameters are
`0 < d ≤ l < ∞`, `v ≥ 0` (the paper: `0 < d ≤ 1 ≤ l`, `v > 0`, Section 5.1), because Section 8.1
applies the proposition at `1 < d ≤ l` (through units of `dR`).
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ

/-- **Proposition 5.1, the solution** (The field at fixed parameters).

"From every continuous initial height, (2.2) has a unique solution, smooth in space at positive
times."

Let `h` be a random height at time `s`, almost surely periodic and independent of the noise
after `s` (for instance a fixed continuous periodic height). Then
1. there is a solution `H` of (2.2) from `h` (`IsKPZSolution`), `H_t` is almost surely
   `flow s t h` at each time `t ≥ s`, and almost surely `H_t` is `C^∞` in space at all times
   `t > s`;
2. two solutions from `h` agree almost surely at all times `t ≥ s`.

Differences of form:
* "Solution" is `IsKPZSolution`: a process continuous in time up to the initial time, `C²` in
  space at ALL positive times almost surely, with jointly continuous derivatives, satisfying
  the equation integrated in time between any two positive times.
* Random initial heights and any initial time `s` are included: `μ` enters the paper through "the
  full height is evolved from `H_0`" (Section 2).
* The identification with `flow`, which is defined by (8.4), is added. -/
def FieldAtFixedParameters.partFlow.Stmt : Prop :=
  ∀ (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞), 0 < d → 0 ≤ v → ENNReal.ofReal d ≤ l → l < ⊤ →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
  ∀ (s : ℝ) (h : Ω → Height), Measurable h → (∀ᵐ ω ∂P, IsPeriodic l (h ω)) →
    Indep (MeasurableSpace.comap h inferInstance) (noiseSigma ξ (Set.Ici s ×ˢ Set.univ)) P →
    (∃ H, IsKPZSolution η d v ξ P s h H ∧
      (∀ t, s ≤ t → ∀ᵐ ω ∂P, H t ω = flow η d v ξ s t (h ω) ω) ∧
      (∀ᵐ ω ∂P, ∀ t, s < t → ContDiff ℝ (⊤ : ℕ∞) (H t ω))) ∧
    ∀ H H', IsKPZSolution η d v ξ P s h H → IsKPZSolution η d v ξ P s h H' →
      ∀ᵐ ω ∂P, ∀ t, s ≤ t → H t ω = H' t ω

/-- **Proposition 5.1, the stationary law.**

"Its stationary law `μ` modulo constants exists, is unique, is invariant under translations and
reflections".

Differences of form:
* `μ` is a law on mean-zero periodic heights (`IsStationaryLaw`). There is no `stationaryLaw` by
  choice; existence and uniqueness is the first conjunct, and the invariances are stated for every
  `μ` with `IsStationaryLaw` (by uniqueness, the stationary law).
* Invariance is stated for every affine isometry `e` of the plane that preserves `lℤ²`
  (`x - y ∈ lℤ² ⇔ e x - e y ∈ lℤ²`): all translations, the reflections in the two axes and in the
  diagonals, and the rotation by `π/2`. The image law is that of `h ∘ e`.
* The stationarity of `μ` at all times and starts, in the forms in which the paper uses it, is the
  background `StationaryInvariance` (part 1) and `StationaryKernel`. -/
def FieldAtFixedParameters.partLaw.Stmt : Prop :=
  ∀ (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞), 0 < d → 0 ≤ v → ENNReal.ofReal d ≤ l → l < ⊤ →
    (∃! μ : Measure Height, IsStationaryLaw η d v l μ) ∧
    ∀ μ : Measure Height, IsStationaryLaw η d v l μ →
    ∀ e : Plane ≃ᵃⁱ[ℝ] Plane, (∀ x y, x - y ∈ lattice l ↔ e x - e y ∈ lattice l) →
      μ.map (fun h : Height => h.comp ⟨e, e.continuous⟩) = μ

/-- **Proposition 5.1, the moments of the stationary law.**

"and satisfies `E[e^{p osc H_0} + ‖∇^j H_0‖_∞^p] < ∞` (`1 ≤ p < ∞`, `j ≥ 1`), uniformly in
`0 < v ≤ 1` for fixed `d, l, p, j`." Two clauses: finiteness at every strength `v > 0`, and one
bound for `0 < v ≤ 1`.

Differences of form:
* The expectation is a lower Lebesgue integral and the supremum is in `[0, ∞]`, so that the bound
  contains finiteness. `‖∇^j h(x)‖` is the norm of the `j`-th derivative as a multilinear map; it is
  equivalent to the Euclidean norm with constants depending on `j`.
* `μ`-almost every height is `C^∞`; this is added, since Lean's derivative of a function that is not
  differentiable is `0`. -/
def FieldAtFixedParameters.partMoments.Stmt : Prop :=
  ∀ (η : Mollifier) (d : ℝ) (l : ℝ≥0∞), 0 < d → ENNReal.ofReal d ≤ l → l < ⊤ →
  ∀ (p : ℝ) (j : ℕ), 1 ≤ p → 1 ≤ j →
    let moment := fun μ : Measure Height => ∫⁻ h : Height, (ENNReal.ofReal (Real.exp (p * osc h)) +
      (⨆ x, ‖iteratedFDeriv ℝ j h x‖ₑ) ^ p) ∂μ
    (∀ v : ℝ, 0 < v → ∀ μ : Measure Height, IsStationaryLaw η d v l μ →
      (∀ᵐ h : Height ∂μ, ContDiff ℝ (⊤ : ℕ∞) h) ∧ moment μ < ⊤) ∧
    ∃ C : ℝ, ∀ v : ℝ, 0 < v → v ≤ 1 →
      ∀ μ : Measure Height, IsStationaryLaw η d v l μ → moment μ ≤ ENNReal.ofReal C

end KPZ
