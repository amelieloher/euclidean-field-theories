module

public import SigmaModel.Defs.Spins
public import Mathlib.Probability.Kernel.WithDensity
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# All-exterior conditional densities
Node b.tilt.productKL and the general measure arguments of u.tilt.rectangle
and u.tilt.rectmom, P2:L5314–5324, L5342. Positive densities define the comparison
kernels at every exterior, including null fibres.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel

/-- Explicit conditional law with base measure and positive density. The
normalizing integral is required positive and finite at every exterior.
The joint density factors as its marginal followed by this kernel. -/
def EntropyExteriorKernel.Stmt : Prop :=
  ∀ (W X : Type*) [MeasurableSpace W] [MeasurableSpace X]
    (ν : Measure W) (base : Measure X) [IsProbabilityMeasure ν] [IsProbabilityMeasure base]
    (f : W × X → ℝ), Measurable f → (∀ p, 0 < f p) →
    (∀ w, Integrable (fun x => f (w, x)) base) →
    (∫⁻ p, ENNReal.ofReal (f p) ∂ν.prod base) = 1 →
    ∃ κ : Kernel W X, IsMarkovKernel κ ∧
      (∀ w, κ w = base.withDensity
        (fun x => ENNReal.ofReal (f (w, x) / (∫ y, f (w, y) ∂base)))) ∧
      (ν.prod base).withDensity (fun p => ENNReal.ofReal (f p)) =
        (ν.withDensity (fun w => ENNReal.ofReal (∫ x, f (w, x) ∂base))) ⊗ₘ κ

/-- Oscillation of energy changes bounds the normalized log ratio, expressed
as mutual measure domination. The statement is pointwise in the exteriors,
and includes comparison to arbitrary mixtures. P2:L5314–5324. -/
def EntropyExteriorRatio.Stmt : Prop :=
  ∀ (W X : Type*) [MeasurableSpace W] [MeasurableSpace X]
    (base : Measure X) [IsProbabilityMeasure base]
    (E : W × X → ℝ) (κ : Kernel W X) [IsMarkovKernel κ],
    Measurable E →
    (∀ w, Integrable (fun x => Real.exp (-E (w, x))) base) →
    (∀ w, κ w = base.withDensity (fun x => ENNReal.ofReal
      (Real.exp (-E (w, x)) / (∫ y, Real.exp (-E (w, y)) ∂base)))) →
    ∀ (w : W) (a : ℝ), 0 ≤ a →
    ∀ (ν : Measure W) [IsProbabilityMeasure ν],
    (∀ w', ∀ x y,
      |(E (w, x) - E (w', x)) - (E (w, y) - E (w', y))| ≤ a) →
      κ w ≤ ENNReal.ofReal (Real.exp a) • (κ ∘ₘ ν) ∧
      κ ∘ₘ ν ≤ ENNReal.ofReal (Real.exp a) • κ w

/-- Comparison of the conditional density on a finite family of rectangles to
the product with each other rectangle fixed at one anchor assignment. For every
coordinate, the change of energy relative to the anchor exterior has oscillation
at most a_i. P2:L5319–5324. A direct telescoping of energy differences over
coordinates gives oscillation at most the sum of a_i, then normalization gives
both dominations. All fibre integrals are assumed finite. -/
def EntropyExteriorProductRatio.Stmt : Prop :=
  ∀ (I : Type*) [Fintype I] [DecidableEq I] (X : I → Type*)
    [∀ i, MeasurableSpace (X i)] (base : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (base i)]
    (E : (∀ i, X i) → ℝ) (anchor : ∀ i, X i) (a : I → ℝ),
    Measurable E → (∀ i, 0 ≤ a i) →
    Integrable (fun z => Real.exp (-E z)) (Measure.pi base) →
    (∀ i, Integrable (fun x => Real.exp (-E (Function.update anchor i x))) (base i)) →
    (∀ i (z : ∀ j, X j) (x y : X i),
      |(E (Function.update z i x) - E (Function.update z i y)) -
        (E (Function.update anchor i x) - E (Function.update anchor i y))| ≤ a i) →
    let ρ := normalize ((Measure.pi base).withDensity
      (fun z => ENNReal.ofReal (Real.exp (-E z))))
    let π := Measure.pi (fun i => normalize ((base i).withDensity
      (fun x => ENNReal.ofReal (Real.exp (-E (Function.update anchor i x))))))
    ρ ≤ ENNReal.ofReal (Real.exp (∑ i, a i)) • π ∧
      π ≤ ENNReal.ofReal (Real.exp (∑ i, a i)) • ρ

/-- Pull a bounded comparison density back through a measurable observation
(P2:L5342). It retains the desired observation marginal, including at exteriors
of zero reference probability, and the full-law density has the same bound. -/
def EntropyDensityLift.Stmt : Prop :=
  ∀ (X Y : Type*) [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (f : X → Y), Measurable f →
    ∀ (ψ : Measure Y) [IsProbabilityMeasure ψ] (a : ℝ), 0 ≤ a →
      ψ ≤ ENNReal.ofReal (Real.exp a) • (μ.map f) →
      ∃ g : Y → ℝ≥0∞, Measurable g ∧
        (∀ y, g y ≤ ENNReal.ofReal (Real.exp a)) ∧
        ψ = (μ.map f).withDensity g ∧
        let ξ := μ.withDensity (g ∘ f)
        IsProbabilityMeasure ξ ∧ ξ.map f = ψ ∧
          ξ ≤ ENNReal.ofReal (Real.exp a) • μ

end SigmaModel


