module

public import SigmaModel.Statements.Bg.Laws.TotalVariation
public import Mathlib.InformationTheory.KullbackLeibler.ChainRule
public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

/-!
# Relative entropy estimates
Nodes b.tilt.entropy, b.tilt.pinsker, b.tilt.productKL, P2:L5342–5361,
P2:L5565–5573 and P2:L5763–5766. The chain and restoration identities are
Mathlib's `klDiv_compProd_eq_add` and `klDiv_compProd_left`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace SigmaModel

/-- Gibbs variational inequality for bounded measurable real tests (P2:L5355, L5569). -/
def EntropyVariational.Stmt : Prop :=
  ∀ (X : Type*) [MeasurableSpace X] (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
    klDiv μ ν ≠ ∞ →
    ∀ (f : X → ℝ) (M : ℝ), Measurable f → (∀ x, |f x| ≤ M) →
      (∫ x, f x ∂μ) ≤ (klDiv μ ν).toReal + Real.log (∫ x, Real.exp (f x) ∂ν)

/-- Pinsker, with the maximum-one TV convention of Paper 1 (P2:L5351, L5763). -/
def EntropyPinsker.Stmt : Prop :=
  ∀ (X : Type*) [MeasurableSpace X] (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
    2 * Bg.tv μ ν ^ 2 ≤ klDiv μ ν

/-- Changing the reference law by a ratio bounded above by exp(a). Measure domination
also covers the application to conditional joint laws on the same exterior marginal.
The case μ = ν gives the cost of a bounded-density tilt (P2:L5342, L5346–5350). -/
def EntropyReferenceChange.Stmt : Prop :=
  ∀ (X : Type*) [MeasurableSpace X] (μ ν ξ : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ξ]
    (a : ℝ), 0 ≤ a → ν ≤ ENNReal.ofReal (Real.exp a) • ξ →
    klDiv μ ξ ≤ klDiv μ ν + ENNReal.ofReal a

/-- Conditional marginal entropies against a product, integrated via composition
products. Supplying the product kernel avoids any choice of conditional versions.
P2:L5346–5351, L5763. The empty product is allowed. -/
def EntropyConditionalProduct.Stmt : Prop :=
  ∀ (W I : Type*) [MeasurableSpace W] [Fintype I]
    (X : I → Type*) [∀ i, MeasurableSpace (X i)]
    (μ : Measure W) [IsProbabilityMeasure μ]
    (κ : Kernel W (∀ i, X i)) [IsMarkovKernel κ]
    (η : ∀ i, Kernel W (X i)) [∀ i, IsMarkovKernel (η i)]
    (π : Kernel W (∀ i, X i)) [IsMarkovKernel π],
    (∀ w, π w = Measure.pi (fun i => η i w)) →
    (∑ i, klDiv (μ ⊗ₘ κ.map (fun x => x i)) (μ ⊗ₘ η i)) ≤
      klDiv (μ ⊗ₘ κ) (μ ⊗ₘ π)

/-- Integrated conditional Pinsker. Countable generation supplies a common
countable family of measurable tests for TV on all fibres (P2:L5351, L5763).
The second conclusion is the squared bound before Cauchy–Schwarz. -/
def EntropyKernelPinsker.Stmt : Prop :=
  ∀ (W X : Type*) [MeasurableSpace W] [MeasurableSpace X]
    [MeasurableSpace.CountablyGenerated X]
    (μ : Measure W) [IsProbabilityMeasure μ]
    (κ η : Kernel W X) [IsMarkovKernel κ] [IsMarkovKernel η],
    Measurable (fun w => Bg.tv (κ w) (η w)) ∧
      2 * (∫⁻ w, Bg.tv (κ w) (η w) ^ 2 ∂μ) ≤ klDiv (μ ⊗ₘ κ) (μ ⊗ₘ η)

/-- Measurable conditional KL, with the integrated identity for a shared
exterior marginal (P2:L5348, L5351). Use Kernel.measurable_rnDeriv,
Kernel.singularPart_eq_zero_iff_absolutelyContinuous and
rnDeriv_measure_compProd_right, including the non-absolutely-continuous case. -/
def EntropyConditionalKL.Stmt : Prop :=
  ∀ (W X : Type*) [MeasurableSpace W] [MeasurableSpace X]
    [MeasurableSpace.CountablyGenerated X]
    (μ : Measure W) [IsProbabilityMeasure μ]
    (κ η : Kernel W X) [IsMarkovKernel κ] [IsMarkovKernel η],
    Measurable (fun w => klDiv (κ w) (η w)) ∧
      klDiv (μ ⊗ₘ κ) (μ ⊗ₘ η) = ∫⁻ w, klDiv (κ w) (η w) ∂μ

/-- The reverse variational bound, useful for proving the conditional product
estimate at P2:L5346–5350. Bounded real log-density truncations suffice,
including arbitrarily large values when KL is infinite. -/
def EntropyVariationalApprox.Stmt : Prop :=
  ∀ (X : Type*) [MeasurableSpace X] (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (b : ℝ≥0∞), b < klDiv μ ν →
    ∃ (f : X → ℝ) (M : ℝ), Measurable f ∧ (∀ x, |f x| ≤ M) ∧
      b < ENNReal.ofReal ((∫ x, f x ∂μ) - Real.log (∫ x, Real.exp (f x) ∂ν))

/-- The product of finitely many probability kernels is a probability kernel
on the dependent product, with pointwise fibre laws. Measurability follows
from the cylinder rectangles and a monotone class argument.
P2:L5322–5323 and L5763. -/
def EntropyProductKernel.Stmt : Prop :=
  ∀ (W I : Type*) [MeasurableSpace W] [Fintype I]
    (X : I → Type*) [∀ i, MeasurableSpace (X i)]
    (η : ∀ i, Kernel W (X i)) [∀ i, IsMarkovKernel (η i)],
    ∃ π : Kernel W (∀ i, X i), IsMarkovKernel π ∧
      ∀ w, π w = Measure.pi (fun i => η i w)

end SigmaModel
