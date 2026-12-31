module

public import SigmaModel.Statements.Bg.Laws.MaximalCoupling
public import SigmaModel.Statements.Bg.Laws.TotalVariation
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Kernel.RadonNikodym

/-!
# b.del.disintegrate, b.conditional-tv, b.gap-tv-kernel
P2:L3927–3932, L4733–4752, L5800–5805, L5950.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel

/-- Common exterior pair submeasure. P2:L3927: disintegrate against the ordinary
exterior marginal, keeping the domination of each interior marginal almost everywhere.
An arbitrary measurable full-carrier path condition survives the joint law equality. -/
def ProbDominatedDisintegration.Stmt : Prop :=
  ∀ (A X : Type*) [MeasurableSpace A] [MeasurableSpace X]
    [StandardBorelSpace X] [Nonempty X] (μ : Measure A) [IsProbabilityMeasure μ]
    (K : Kernel A X) [IsMarkovKernel K]
    (γ : Measure (A × (X × X))),
    γ.map (fun p => (p.1, p.2.1)) ≤ μ ⊗ₘ K →
    γ.map (fun p => (p.1, p.2.2)) ≤ μ ⊗ₘ K →
    ∃ C : Kernel A (X × X), IsFiniteKernel C ∧ γ = μ ⊗ₘ C ∧
      ∀ᵐ a ∂μ, (C a).map Prod.fst ≤ K a ∧ (C a).map Prod.snd ≤ K a

/-- On countably generated targets the conditional TV has a measurable optimal
event (a Hahn set from the kernel RN derivatives) at every parameter. P2:L4733. -/
def ProbConditionalTV.Stmt : Prop :=
  ∀ (A X : Type*) [MeasurableSpace A] [MeasurableSpace X]
    [MeasurableSpace.CountablyGenerated X]
    (K L : Kernel A X) [IsMarkovKernel K] [IsMarkovKernel L],
    Measurable (fun a => Bg.tv (K a) (L a)) ∧
    ∃ s : Set (A × X), MeasurableSet s ∧
      ∀ a, K a {x | (a, x) ∈ s} - L a {x | (a, x) ∈ s} = Bg.tv (K a) (L a)

/-- Maximal coupling with parameter-dependent common dominating measure K+L.
P2:L4733–4752. The measurable coupling is valid pointwise. -/
def ProbConditionalCoupling.Stmt : Prop :=
  ∀ (A X : Type*) [MeasurableSpace A] [MeasurableSpace X]
    [MeasurableSpace.CountablyGenerated X] [MeasurableEq X]
    (K L : Kernel A X) [IsMarkovKernel K] [IsMarkovKernel L],
    ∃ C : Kernel A (X × X), IsMarkovKernel C ∧ ∀ a,
      Bg.IsCoupling (K a) (L a) (C a) ∧
      C a {p | p.1 ≠ p.2} = Bg.tv (K a) (L a)

/-- Any coupling bounds TV by disagreement probability. P2:L5945–5950. -/
def ProbTVCoupling.Stmt : Prop :=
  ∀ (X : Type*) [MeasurableSpace X] [MeasurableEq X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (γ : Measure (X × X)), Bg.IsCoupling μ ν γ →
    Bg.tv μ ν ≤ γ {p | p.1 ≠ p.2}

end SigmaModel
