module

public import SigmaModel.Defs.Spins
public import SigmaModel.Statements.Bg.Laws.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# b.gap-density, b.gap-adaptive
P2:L5778–5785, L5933–5950, L6095–6097.
The two fields share the next reveal set, which can depend on their joint past.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel

/-- Overwrite precisely the fixed coordinates; the other values come from the fresh array. -/
def probPatch {I : Type*} [DecidableEq I] {X : I → Type*}
    (s : Finset I) (x y : ∀ i, X i) : ∀ i, X i :=
  fun i => if i ∈ s then x i else y i

/-- All-point conditional full-array law given coordinates s of x. Drawing unused
base coordinates has no effect. Positivity of the normalizer is proved below. -/
noncomputable def probPrescribedLaw {I : Type*} [Fintype I] [DecidableEq I]
    {X : I → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) (w : (∀ i, X i) → ℝ≥0∞)
    (s : Finset I) (x : ∀ i, X i) : Measure (∀ i, X i) :=
  (normalize ((Measure.pi μ).withDensity (fun y => w (probPatch s x y)))).map
    (probPatch s x)

/-- The normalization and kernel existence at every prescription.
P2:L5778. The empty set gives the original law and the whole set fixes the array. -/
def ProbPrescribedKernel.Stmt : Prop :=
  ∀ (I : Type*) [Fintype I] [DecidableEq I] (X : I → Type*) [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (w : (∀ i, X i) → ℝ≥0∞) (lo hi : ℝ≥0∞), 0 < lo → hi < ∞ →
    Measurable w → (∀ x, lo ≤ w x ∧ w x ≤ hi) →
    ∃ K : Finset I → Kernel (∀ i, X i) (∀ i, X i),
      (∀ s, IsMarkovKernel (K s)) ∧ (∀ s x, K s x = probPrescribedLaw μ w s x)

/-- Conditional law depends only on prescribed values, and is supported on them.
P2:L5778 and L5933. -/
def ProbPrescribedSupport.Stmt : Prop :=
  ∀ (I : Type*) [Fintype I] [DecidableEq I] (X : I → Type*)
    [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSingletonClass (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (w : (∀ i, X i) → ℝ≥0∞) (lo hi : ℝ≥0∞), 0 < lo → hi < ∞ →
    Measurable w → (∀ x, lo ≤ w x ∧ w x ≤ hi) →
    ∀ (s : Finset I) (x y : ∀ i, X i),
      ((∀ i ∈ s, x i = y i) → probPrescribedLaw μ w s x = probPrescribedLaw μ w s y) ∧
      probPrescribedLaw μ w s x {z | ∀ i ∈ s, z i = x i} = 1

/-- Pointwise tower under arbitrary compatible fixed assignments and nested reveal sets.
The second conditional law uses only the values actually revealed.
P2:L5778–5785, L5933. -/
def ProbPrescribedTower.Stmt : Prop :=
  ∀ (I : Type*) [Fintype I] [DecidableEq I] (X : I → Type*) [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (w : (∀ i, X i) → ℝ≥0∞) (lo hi : ℝ≥0∞), 0 < lo → hi < ∞ →
    Measurable w → (∀ x, lo ≤ w x ∧ w x ≤ hi) →
    ∀ (s t : Finset I), s ⊆ t →
      ∀ (x : ∀ i, X i) (K : Kernel (∀ i, X i) (∀ i, X i)) [IsMarkovKernel K],
        (∀ y, K y = probPrescribedLaw μ w t y) →
        (probPrescribedLaw μ w s x).bind K = probPrescribedLaw μ w s x

/-- Joint reveal state. The two arrays hold the values revealed so far.
Unrevealed coordinates are placeholders. -/
abbrev ProbRevealState (I Y : Type*) := Finset I × (Y × Y)

/-- Preservation of each completion law under a single adaptive step.
The next revealed set is chosen from the joint past, and a coupling of the two
current conditional full laws supplies its values. The next state forgets all
unrevealed draws. P2:L5933. -/
def ProbAdaptiveReveal.Stmt : Prop :=
  ∀ (I : Type*) [Fintype I] [DecidableEq I] (X : I → Type*) [∀ i, MeasurableSpace (X i)]
    [MeasurableSpace (Finset I)] [MeasurableSingletonClass (Finset I)]
    (K L : Finset I → Kernel (∀ i, X i) (∀ i, X i))
    [∀ s, IsMarkovKernel (K s)] [∀ s, IsMarkovKernel (L s)],
    (∀ s t : Finset I, s ⊆ t → ∀ x,
      (K s x).bind (K t) = K s x ∧ (L s x).bind (L t) = L s x) →
    (∀ s x y, (∀ i ∈ s, x i = y i) → K s x = K s y ∧ L s x = L s y) →
    ∀ (pick : ProbRevealState I (∀ i, X i) → Finset I)
      (T : Kernel (ProbRevealState I (∀ i, X i)) (ProbRevealState I (∀ i, X i)))
      [IsMarkovKernel T],
      Measurable pick → (∀ z, z.1 ⊆ pick z) →
      (∀ z, ∃ γ : Measure ((∀ i, X i) × (∀ i, X i)),
        Bg.IsCoupling (K z.1 z.2.1) (L z.1 z.2.2) γ ∧
        T z = γ.map (fun v => (pick z,
          probPatch (pick z) v.1 z.2.1, probPatch (pick z) v.2 z.2.2))) →
      ∀ z (K' L' : Kernel (ProbRevealState I (∀ i, X i)) (∀ i, X i))
        [IsMarkovKernel K'] [IsMarkovKernel L'],
        (∀ y, K' y = K y.1 y.2.1 ∧ L' y = L y.1 y.2.2) →
        (T z).bind K' = K' z ∧ (T z).bind L' = L' z

/-- Finite inhomogeneous steps: completing under kernels that are invariant under
the next reveal preserves the initial marginal. P2:L5933, L6097. -/
def ProbAdaptiveCompletion.Stmt : Prop :=
  ∀ (S X : Type*) [MeasurableSpace S] [MeasurableSpace X]
    (K : Kernel S X) [IsMarkovKernel K] (T : ℕ → Kernel S S)
    [∀ j, IsMarkovKernel (T j)] (μ : ℕ → Measure S),
    (∀ j s, (T j s).bind K = K s) →
    (∀ j, μ (j+1) = (μ j).bind (T j)) →
    (∀ j, IsProbabilityMeasure (μ j)) →
    ∀ j, (μ j).bind K = (μ 0).bind K

/-- Bounded trial failure estimate; successful states are absorbing for failure.
P2:L5945–5948, L6095–6097. -/
def ProbAdaptiveFailure.Stmt : Prop :=
  open Classical in
  ∀ (S : Type*) [MeasurableSpace S] (T : ℕ → Kernel S S)
    [∀ j, IsMarkovKernel (T j)] (μ : ℕ → Measure S) (F : Set S) (p : ℝ≥0∞),
    MeasurableSet F → p ≤ 1 → (∀ j, IsProbabilityMeasure (μ j)) →
    (∀ j, μ (j+1) = (μ j).bind (T j)) →
    (∀ j s, T j s F ≤ if s ∈ F then 1-p else 0) →
    ∀ j, μ j F ≤ (1-p)^j

end SigmaModel
