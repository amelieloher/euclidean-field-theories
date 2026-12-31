module

public import SigmaModel.Statements.Bg.Laws.Basic
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# b.wasserstein

Users l.field.coupling, p.field.rate/profiles and p.field.rate/sobolev at L8170–L8176,
L8230–L8236, L8266–L8278 and L8299–L8304. Costs are in the Euclidean, path supremum
or negative Sobolev metric of the application.

Reference proofs: the formalization of the four-dimensional model, archive/v1/Phi44/Transport/Coupling.lean, exists_gluing,
and Wasserstein.lean, wasserstein2_le_add_of_mem_couplings, wasserstein2_triangle and
wasserstein2_map_le.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel.Bg

/-- Root mean square distance under a joint law, with infinity allowed. -/
noncomputable def couplingRms {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X]
    (π : Measure (X × X)) : ℝ≥0∞ :=
  (∫⁻ p, edist p.1 p.2 ^ 2 ∂π) ^ (1 / 2 : ℝ)

/-- Infimum of root mean square distance over couplings. For probability marginals
there is always the independent product coupling. -/
noncomputable def wasserstein2 {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X]
    (μ ν : Measure X) : ℝ≥0∞ :=
  ⨅ (π : Measure (X × X)) (_ : IsCoupling μ ν π), couplingRms π

/-- Glue two couplings over their common marginal. The grid interpolants and Fourier
projections supply this marginal at L8268–L8278 and L8299–L8304. The spaces in
these applications are standard Borel. -/
def CouplingGlue.Stmt : Prop :=
  ∀ (X Y Z : Type*) [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [StandardBorelSpace X] [StandardBorelSpace Z]
    (μ : Measure X) (ν : Measure Y) (ξ : Measure Z) [IsProbabilityMeasure ν]
    (π : Measure (X × Y)) (σ : Measure (Y × Z)),
    IsCoupling μ ν π → IsCoupling ν ξ σ →
    ∃ γ : Measure (X × Y × Z),
      γ.map (fun p => (p.1, p.2.1)) = π ∧ γ.map Prod.snd = σ

/-- Lift a coupling of measured profiles to a joint law of the original variables.
The projections are measurable evaluations or continuous finite-dimensional
projections in L8171, L8268 and L8299. The source variables take values in standard
Borel spaces, which supplies the disintegrations used to lift the coupling. -/
def CouplingLift.Stmt : Prop :=
  ∀ (X Y A B : Type*) [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace A] [MeasurableSpace B] [StandardBorelSpace X] [StandardBorelSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : X → A) (g : Y → B), Measurable f → Measurable g →
    ∀ π : Measure (A × B), IsCoupling (μ.map f) (ν.map g) π →
      ∃ γ : Measure (X × Y), IsCoupling μ ν γ ∧ γ.map (Prod.map f g) = π

/-- A triangle bound with a joint law witnessing the sum of the original errors,
and the triangle inequality for the infimum. This uses extended nonnegative
second moments; the rate bounds give finiteness at L8278 and L8301. -/
def Wasserstein.Stmt : Prop :=
  ∀ (X : Type*) [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [StandardBorelSpace X]
    (μ ν ξ : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ξ],
    wasserstein2 μ ξ ≤ wasserstein2 μ ν + wasserstein2 ν ξ ∧
      ∀ (π σ : Measure (X × X)), IsCoupling μ ν π → IsCoupling ν ξ σ →
        ∃ γ : Measure (X × X), IsCoupling μ ξ γ ∧
          couplingRms γ ≤ couplingRms π + couplingRms σ

/-- Apply the Lipschitz map to the two coordinates of any coupling. The Lipschitz
constant is supplied by interpolation or by the finite-mode embedding in
L8268 and L8299; these uses take constant one. -/
def WassersteinMap.Stmt : Prop :=
  ∀ (X Y : Type*) [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (L : ℝ≥0) (f : X → Y), LipschitzWith L f →
    wasserstein2 (μ.map f) (ν.map f) ≤ (L : ℝ≥0∞) * wasserstein2 μ ν ∧
    ∀ π : Measure (X × X), IsCoupling μ ν π →
      IsCoupling (μ.map f) (ν.map f) (π.map (Prod.map f f)) ∧
      couplingRms (π.map (Prod.map f f)) ≤ (L : ℝ≥0∞) * couplingRms π

end SigmaModel.Bg
