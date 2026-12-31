module

public import Phi44.Defs.P1b.Critical
public import Phi44.Statements.P1.SusceptibilityAsymptotics

/-!
# Background statements for the dynamics (paper, lines 199–206 and Lemma 13.1)

What makes Theorem D and Proposition 1.3, which quantify over all solutions, statements about THE dynamics of the paper.

* `LatticeNoiseWithInitialField.Stmt` (background, not in the paper): a white noise on `[0,∞) × ℤ⁴` and an independent field of
  any given law exist on one probability space (Kolmogorov extension for the isonormal process, then a product space).
* `CriticalLangevinExists.Stmt` (the paper's, Lemma 13.1 `l.dynlimit`, line 4465, existence): on any such space there is a
  solution with the given initial field.
* `CriticalLangevinUnique.Stmt` (the paper's, Lemma 13.1, line 4472, uniqueness): two solutions with the same noise and
  initial field agree; the paper's argument is pathwise.
* `CriticalLangevinStationaryReversible.Stmt` (the paper's, Lemma 13.1: "It is stationary and reversible").
* `LinearDynamicsExists.Stmt` (background, not in the paper): the linear dynamics (e.linear) has a solution for `η, ν > 0`
  (Gaussian construction: `Φ(t) = e^{tηνΔ}Φ(0) + √(2η)∫₀ᵗ e^{(t−s)ηνΔ}ξ(s) ds`, with a version continuous in `𝓢'(ℝ⁴)`, by
  Mitoma's theorem, hence with tested paths continuous for all test functions outside one null set).
* `LinearDynamicsUniqueLaw.Stmt` (background; taken for granted at line 5008, "the solution of (e.linear)"): the tested paths
  of every solution are a.e.-measurable and have one law. Proof: one null set for all test functions gives
  equicontinuity on compact time intervals (Banach–Steinhaus on `𝓢`), so the weak form implies the mild form.
* `FreeFieldCovarianceIntegrable.Stmt` (background): the two Bochner integrals of
  `freeFieldCovariance ν f h` converge absolutely for all Schwartz `f`, `h`, so the covariance of `Φ(0)` in `IsLinearSolution`
  is the paper's `⟨f, [ν(−Δ)]^{-1}h⟩` (line 206). Asserted by every statement that reads `IsLinearSolution`.

Independence of the noise means independence of its values on `L²` (`noiseLpCoordinates`).

Lemma 13.1 also asserts the convergence of the torus solutions; that part is not needed for the definitions and belongs to
the statement of `l.dynlimit`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace Phi44

/-- Background: for every probability measure `μ` on fields there are, on one probability space, a white noise on
`[0,∞) × ℤ⁴` and a field of law `μ` independent of it. -/
def LatticeNoiseWithInitialField.Stmt : Prop :=
  ∀ μ : Measure Field, IsProbabilityMeasure μ →
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (ξ : (ℝ × Site → ℝ) → Ω → ℝ) (φ₀ : Ω → Field),
      IsProbabilityMeasure P ∧ IsWhiteNoise latticeNoiseIntensity ξ P ∧ HasLaw φ₀ μ P ∧
        IndepFun φ₀ (noiseLpCoordinates latticeNoiseIntensity ξ) P

/-- Lemma 13.1 (`l.dynlimit`, line 4465), existence: "For an initial field with the law `μ`, independent of the noise,
equation (e.langevin) has [a] solution such that, for every `t`, the sum `∑ₓ e^{-|x|} sup_{t'≤t} φ(t',x)²` is finite."
The conclusion contains `CriticalLawWellDefined g`, outside the quantifier over solutions, so
`criticalMass g` and `criticalLaw g` read by `HasLaw` and `IsCriticalLangevin` are the paper's (Theorem A gives it). -/
def CriticalLangevinExists.Stmt : Prop :=
  ∃ g₀ > (0 : ℝ), ∀ g ∈ Set.Ioo 0 g₀,
    CriticalLawWellDefined g ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : (ℝ × Site → ℝ) → Ω → ℝ) (φ₀ : Ω → Field),
      IsWhiteNoise latticeNoiseIntensity ξ P → HasLaw φ₀ (criticalLaw g) P →
        IndepFun φ₀ (noiseLpCoordinates latticeNoiseIntensity ξ) P →
        ∃ φ : ℝ → Ω → Field, φ 0 = φ₀ ∧ IsCriticalLangevin g ξ φ P

/-- Lemma 13.1 (`l.dynlimit`, line 4465), uniqueness: two solutions in the class of the lemma with the same noise and a.s. the
same initial field agree a.s. at all times `t ≥ 0`. The conclusion contains
`CriticalLawWellDefined g`, so `criticalMass g` and `criticalLaw g` read by `IsCriticalLangevin` are the paper's. -/
def CriticalLangevinUnique.Stmt : Prop :=
  ∃ g₀ > (0 : ℝ), ∀ g ∈ Set.Ioo 0 g₀,
    CriticalLawWellDefined g ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : (ℝ × Site → ℝ) → Ω → ℝ) (φ φ' : ℝ → Ω → Field),
      IsCriticalLangevin g ξ φ P → IsCriticalLangevin g ξ φ' P → (∀ᵐ ω ∂P, φ 0 ω = φ' 0 ω) →
        ∀ᵐ ω ∂P, ∀ t, 0 ≤ t → φ t ω = φ' t ω

/-- Lemma 13.1 (`l.dynlimit`, line 4465): the solution "is stationary and reversible". The
conclusion contains `CriticalLawWellDefined g`, so `criticalMass g` and `criticalLaw g` read by `IsCriticalLangevin` are the
paper's. -/
def CriticalLangevinStationaryReversible.Stmt : Prop :=
  ∃ g₀ > (0 : ℝ), ∀ g ∈ Set.Ioo 0 g₀,
    CriticalLawWellDefined g ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : (ℝ × Site → ℝ) → Ω → ℝ) (φ : ℝ → Ω → Field),
      IsCriticalLangevin g ξ φ P → IsStationaryProcess φ P ∧ IsReversibleProcess φ P

/-- Background: the integrals in `freeFieldCovariance` (line 206) converge absolutely for all
Schwartz test functions `f`, `h`: for every `x` the inner integrand `y ↦ f(x)h(y)/(4π²|x−y|²)` is integrable (`|x−y|^{-2}` is
locally integrable in dimension four and `h` decays), and the inner integral is integrable in `x` (it is bounded by
`C(‖h‖_∞ + ‖h‖_1)|f(x)|`). The value at `y = x` (a junk `/0 = 0`) is on a null set. -/
def FreeFieldCovarianceIntegrable.Stmt : Prop :=
  ∀ f h : SchwartzTestFn,
    (∀ x : Space, Integrable (fun y : Space => f x * h y / (4 * Real.pi ^ 2 * ‖x - y‖ ^ 2))) ∧
    Integrable (fun x : Space => ∫ y : Space, f x * h y / (4 * Real.pi ^ 2 * ‖x - y‖ ^ 2))

/-- Background: the linear dynamics (e.linear, line 204) with mobility `η > 0` and stiffness `ν > 0` has a solution. The
conclusion also asserts `FreeFieldCovarianceIntegrable.Stmt` (the covariance read by `IsLinearSolution` is the
paper's). -/
def LinearDynamicsExists.Stmt : Prop :=
  FreeFieldCovarianceIntegrable.Stmt ∧ ∀ η ν : ℝ, 0 < η → 0 < ν →
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (ξ : (ℝ × Space → ℝ) → Ω → ℝ)
      (Φ : ℝ → Ω → RealDistribution), IsProbabilityMeasure P ∧ IsLinearSolution η ν ξ Φ P

/-- Background (line 5008, "the solution of (e.linear)"): for `η, ν > 0` the tested paths of every solution of the linear
dynamics are a.e.-measurable, and any two solutions, on any probability spaces, have the same law of tested paths. The
conclusion also asserts `FreeFieldCovarianceIntegrable.Stmt`. -/
def LinearDynamicsUniqueLaw.Stmt : Prop :=
  FreeFieldCovarianceIntegrable.Stmt ∧ ∀ η ν : ℝ, 0 < η → 0 < ν →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : (ℝ × Space → ℝ) → Ω → ℝ) (Φ : ℝ → Ω → RealDistribution), IsLinearSolution η ν ξ Φ P →
    ∀ (Ω' : Type) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
      (ξ' : (ℝ × Space → ℝ) → Ω' → ℝ) (Φ' : ℝ → Ω' → RealDistribution), IsLinearSolution η ν ξ' Φ' P' →
    ∀ (n : ℕ) (f : Fin n → SchwartzTestFn),
      AEMeasurable (testedPath Φ f) P ∧ P.map (testedPath Φ f) = P'.map (testedPath Φ' f)

end Phi44
