module

public import SigmaModel.Statements.Bg.Laws.TotalVariation
public import Mathlib.InformationTheory.KullbackLeibler.ChainRule
public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

/-!
# b.gap-entropy
P2:L5870–5874, L5937–5939, L6028–6031.
The other entropy estimates are in Statements/Entropy/Relative.lean or Mathlib.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace SigmaModel

/-- Mixture Jensen bound for laws with a shared conditional density.
Positive finite pointwise bounds ensure that all logarithms are integrable.
P2:L5872–5873. -/
def ProbEntropyMixture.Stmt : Prop :=
  ∀ (U Y : Type*) [MeasurableSpace U] [MeasurableSpace Y]
    (μ ν : Measure U) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (ρ : Measure Y) [IsProbabilityMeasure ρ] (p : U × Y → ℝ)
    (K : Kernel U Y) [IsMarkovKernel K] (a b : ℝ),
    0 < a → a ≤ b → Measurable p → (∀ z, a ≤ p z ∧ p z ≤ b) →
    (∀ u, K u = ρ.withDensity fun y => ENNReal.ofReal (p (u,y))) →
    klDiv (μ.bind K) (ν.bind K) ≠ ∞ ∧
    (klDiv (μ.bind K) (ν.bind K)).toReal ≤
      (∫ z, Real.log (p z) ∂(μ ⊗ₘ K)) -
        (∫ z, Real.log (p z) ∂(ν.prod (μ.bind K)))

/-- Entropy bounds the common mass of two normalized positive bounded densities.
P2:L5939. -/
def ProbEntropyOverlap.Stmt : Prop :=
  ∀ (Y : Type*) [MeasurableSpace Y] (ρ : Measure Y) [IsProbabilityMeasure ρ]
    (p q : Y → ℝ) (a b : ℝ),
    0 < a → a ≤ b → Measurable p → Measurable q →
    (∀ y, a ≤ p y ∧ p y ≤ b ∧ a ≤ q y ∧ q y ≤ b) →
    (∫ y, p y ∂ρ) = 1 → (∫ y, q y ∂ρ) = 1 →
    let μ := ρ.withDensity (fun y => ENNReal.ofReal (p y))
    let ν := ρ.withDensity (fun y => ENNReal.ofReal (q y))
    klDiv μ ν ≠ ∞ ∧
    Real.exp (-(klDiv μ ν).toReal) ≤ (∫ y, Real.sqrt (p y * q y) ∂ρ)^2 ∧
      (∫ y, Real.sqrt (p y * q y) ∂ρ)^2 ≤ 2 * ∫ y, min (p y) (q y) ∂ρ

/-- Binary entropy bound for an event with exponentially small reference mass.
P2:L6030. The extended-real form also includes infinite entropy and zero mass. -/
def ProbEntropyRareEvent.Stmt : Prop :=
  ∀ (Y : Type*) [MeasurableSpace Y] (μ ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (B : Set Y) (s : ℝ), MeasurableSet B → 0 ≤ s →
    ν B ≤ ENNReal.ofReal (Real.exp (-s)) →
      ENNReal.ofReal s * μ B ≤ klDiv μ ν + ENNReal.ofReal (Real.log 2)

end SigmaModel
