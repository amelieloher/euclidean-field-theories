module

public import SigmaModel.Statements.Bg.Process.Basic
public import Mathlib.Probability.Kernel.Composition.Comp

/-!
# b.path-process

From the Feller semigroup and its fourth-moment bound to the path used at
L225–L226, L462 and L490–L493. The initial law for the paper is the Gibbs probability.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace SigmaModel.Bg

/-- The Mathlib kernel representation of the Feller operators.
Port MarkovProcess, Kernel/PositiveC0SemigroupFeller.lean,
isFellerKernelSemigroup_kernelSemigroup and kernelSemigroup_c0Operator.
Conservativity follows by testing one. License in MarkovProcess/LICENSE (Apache 2.0). -/
def FellerKernel.Stmt : Prop :=
  ∀ {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (P : ℝ≥0 → C(X, ℝ) →L[ℝ] C(X, ℝ)), IsProcessFeller P →
    ∃ K : ℝ≥0 → Kernel X X, (∀ t, IsMarkovKernel (K t)) ∧
      K 0 = Kernel.id ∧ (∀ s t, K (s + t) = (K t).comp (K s)) ∧
      ∀ t f x, P t f x = ∫ y, f y ∂K t x

/-- Finite-dimensional laws starting at μ, including repeated times and complex
tests. All evaluations and their finite products are measurable for the Borel
structure of continuous paths. Compactness of the state space bounds the tests. -/
def IsFellerPathLaw {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (P : ℝ≥0 → C(X, ℝ) →L[ℝ] C(X, ℝ)) (μ : Measure X)
    (ν : @Measure C(ℝ≥0, X) (borel _)) : Prop :=
  letI : MeasurableSpace C(ℝ≥0, X) := borel _
  IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧ ∀ t l,
    ∫ path, processProd path t l ∂ν = ∫ x, processComplex (P t) (processIter P l) x ∂μ

/-- Port MarkovProcess, Main.lean,
IsFellerKernelSemigroup.existsUnique_continuousProcess_of_hasKolmogorovMoments
(LICENSE, Apache 2.0). Integrate the path kernel against μ, and identify the
finite-set laws with the iterates, multiplying tests at repeated times. Use
Feller/BackwardC0Integral.lean, backwardC0_apply_eq_integral_finiteTimeKernel,
and Path/MeasureIdentification.lean, map_denseRestriction_injective.
`SpinGibbsHeat` supplies M (depending on the energy and the spin product). -/
def ContinuousKernelPath.Stmt : Prop :=
  ∀ {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (P : ℝ≥0 → C(X, ℝ) →L[ℝ] C(X, ℝ)) (K : ℝ≥0 → Kernel X X),
    IsProcessFeller P → (∀ t, IsMarkovKernel (K t)) →
    K 0 = Kernel.id → (∀ s t, K (s + t) = (K t).comp (K s)) →
    (∀ t f x, P t f x = ∫ y, f y ∂K t x) →
    (∃ M : ℝ≥0, ∀ h x, P h (processFourthTest x) x ≤ (M : ℝ) * (h : ℝ) ^ 2) →
    ∀ (μ : Measure X), IsProbabilityMeasure μ →
    ∃! ν : @Measure C(ℝ≥0, X) (borel _), IsFellerPathLaw P μ ν

end SigmaModel.Bg
