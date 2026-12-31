module

public import SigmaModel.Defs.Spins
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Kernel.WithDensity

/-!
# b.hist.kernels, b.gap-density
P2:L1791–1798, L1823–1833, L1866–1878, L1947, L5778–5785.
Explicit normalization on finite reference spaces and pointwise conditioning.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel

/-- The positive finite normalizer, including the case of vanishing weights. -/
def ProbNormalizeKernel.Stmt : Prop :=
  ∀ (A X : Type*) [MeasurableSpace A] [MeasurableSpace X]
    (ν : Measure X) [IsFiniteMeasure ν] (w : A → X → ℝ≥0∞),
    Measurable (Function.uncurry w) →
    (∀ a, (ν.withDensity (w a)) Set.univ ≠ 0) →
    (∀ a, (ν.withDensity (w a)) Set.univ ≠ ∞) →
    ∃ K : Kernel A X, IsMarkovKernel K ∧
      ∀ a, K a = normalize (ν.withDensity (w a))

/-- Joint density obtained from a marginal density and its normalized fibres.
P2:L1866–1876, L5778. The equality needs only positive finite fibre masses. -/
def ProbDensityDisintegration.Stmt : Prop :=
  ∀ (A X : Type*) [MeasurableSpace A] [MeasurableSpace X]
    (μ : Measure A) [IsFiniteMeasure μ] (ν : Measure X) [IsFiniteMeasure ν]
    (w : A → X → ℝ≥0∞) (K : Kernel A X) [IsMarkovKernel K],
    Measurable (Function.uncurry w) →
    (∀ a, (ν.withDensity (w a)) Set.univ ≠ 0) →
    (∀ a, (ν.withDensity (w a)) Set.univ ≠ ∞) →
    (∀ a, K a = normalize (ν.withDensity (w a))) →
    (μ.prod ν).withDensity (Function.uncurry w) =
      (μ.withDensity fun a => ∫⁻ x, w a x ∂ν) ⊗ₘ K

/-- Ratio oscillation controls normalized density ratios at every point.
P2:L5780–5785. The two bounded energies can be restrictions with different
exterior prescriptions. Both normalizers are strictly positive. -/
def ProbDensityRatioOscillation.Stmt : Prop :=
  ∀ (X : Type*) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (W V : X → ℝ) (M ε : ℝ), 0 ≤ M → 0 ≤ ε → Measurable W → Measurable V →
    (∀ x, |W x| ≤ M ∧ |V x| ≤ M) →
    (∀ x y, |(W x - V x) - (W y - V y)| ≤ ε) →
    let Z := ∫ x, Real.exp (-W x) ∂μ
    let Z' := ∫ x, Real.exp (-V x) ∂μ
    let p := fun x => Real.exp (-W x) / Z
    let q := fun x => Real.exp (-V x) / Z'
    0 < Z ∧ 0 < Z' ∧
    (∀ x, |Real.log (p x / q x)| ≤ ε) ∧
    (μ.withDensity fun x => ENNReal.ofReal (p x)) ≤
      ENNReal.ofReal (Real.exp ε) • (μ.withDensity fun x => ENNReal.ofReal (q x))

end SigmaModel
