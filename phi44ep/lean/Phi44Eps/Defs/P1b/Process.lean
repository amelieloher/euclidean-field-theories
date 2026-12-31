module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.HasLaw
public import Mathlib.Topology.Instances.NNReal.Lemmas

/-!
# Processes in continuous time: stationarity, reversibility, laws of paths, time correlations

Generic notions for the dynamics of Theorems F, G and Sections 15 to 20. The time is `ℝ≥0`. A process with values in `E` is a
map `φ : ℝ≥0 → Ω → E`; for fields `E = X → ℝ`.

* `IsStationaryProcess`, `IsReversibleProcess` (line 364, "It is stationary and reversible"): invariance of the
  finite-dimensional laws under time shifts, and under the time reversal `t ↦ T − t` of every interval `[0,T]`.
* `HasPathLaw φ P Q`: `Q` is the law of the paths of `φ` on `C([0,∞), E)` with the compact-open topology. For `E = X → ℝ` with
  the product topology this is the space of line 5793, "functions from `[0,∞)` to `ℝ^{ℤ³}` that are continuous at every site, with
  uniform convergence on bounded time intervals at every site". Weak convergence there is the convergence "in law, at finitely
  many sites and uniformly on bounded time intervals" of line 364. No default value for discontinuous paths is used.
* `timeCorr φ P x y t = 𝔼[φ(0,x) φ(t,y)]`, the time correlations shared by all statements on the dynamics (lines 366, 379, 5723),
  as a function of real `t` (constant for `t ≤ 0`; only derivatives at `t > 0` are used).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Phi44Eps

variable {Ω : Type*} [MeasurableSpace Ω]

section General

variable {E : Type*} [MeasurableSpace E]

/-- The process `φ` is stationary (line 364): its values are random elements of `E`, and its finite-dimensional laws do not
change under shifts of the time. -/
structure IsStationaryProcess (φ : ℝ≥0 → Ω → E) (P : Measure Ω) : Prop where
  aemeasurable : ∀ t, AEMeasurable (φ t) P
  map_shift : ∀ (s : ℝ≥0) (n : ℕ) (t : Fin n → ℝ≥0),
    P.map (fun ω i => φ (t i + s) ω) = P.map (fun ω i => φ (t i) ω)

/-- The process `φ` is reversible (line 364): on every interval `[0,T]` the process `t ↦ φ (T − t)` has the same
finite-dimensional laws as `φ`. -/
structure IsReversibleProcess (φ : ℝ≥0 → Ω → E) (P : Measure Ω) : Prop where
  aemeasurable : ∀ t, AEMeasurable (φ t) P
  map_reverse : ∀ (T : ℝ≥0) (n : ℕ) (t : Fin n → ℝ≥0), (∀ i, t i ≤ T) →
    P.map (fun ω i => φ (T - t i) ω) = P.map (fun ω i => φ (t i) ω)

/-- `Q` is the law of the paths of the process `φ` on the space of continuous functions `[0,∞) → E` with locally uniform
convergence: `φ` has almost surely the paths of a random element of this space with the law `Q`. -/
def HasPathLaw [TopologicalSpace E] (φ : ℝ≥0 → Ω → E) (P : Measure Ω) (Q : Measure C(ℝ≥0, E)) : Prop :=
  ∃ Z : Ω → C(ℝ≥0, E), HasLaw Z Q P ∧ ∀ᵐ ω ∂P, ∀ t, Z ω t = φ t ω

end General

variable {X : Type*}

/-- The time correlation `𝔼[φ(0,x) φ(t,y)]` of a random field that depends on the time (lines 366, 5723). Integrability of the
product is asserted wherever it is read. -/
noncomputable def timeCorr (φ : ℝ≥0 → Ω → X → ℝ) (P : Measure Ω) (x y : X) (t : ℝ) : ℝ :=
  ∫ ω, φ 0 ω x * φ t.toNNReal ω y ∂P

/-- The time correlation `𝔼[F(φ(0)) G(φ(t))]` of two functions of the field (lines 366, 379, 5687). -/
noncomputable def observableCorr (φ : ℝ≥0 → Ω → X → ℝ) (P : Measure Ω) (F G : (X → ℝ) → ℝ) (t : ℝ) : ℝ :=
  ∫ ω, F (φ 0 ω) * G (φ t.toNNReal ω) ∂P

/-- `𝔼[φ(0,x) φ(t,y)]` is the correlation of the functions `φ ↦ φ(x)` and `φ ↦ φ(y)`. -/
theorem timeCorr_eq_observableCorr (φ : ℝ≥0 → Ω → X → ℝ) (P : Measure Ω) (x y : X) (t : ℝ) :
    timeCorr φ P x y t = observableCorr φ P (fun ψ => ψ x) (fun ψ => ψ y) t := rfl

end Phi44Eps
