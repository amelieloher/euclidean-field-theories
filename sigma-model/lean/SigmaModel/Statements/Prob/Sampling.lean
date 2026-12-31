module

public import SigmaModel.Defs.Spins
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Kernel.Representation
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Probability.ProductMeasure

/-!
# b.measurable-sampler, b.tilt.rejection
P2:L4565–4567, L4596–4604, L4701, L5668–5688.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel

/-- Sampling in a compact metric space with nonempty compact admissible fibres.
P2:L4567 requires admissibility even on null seeds. The closed graph here is on
a metric parameter space (boundary spins or local support), with Borel measurability. -/
def ProbMeasurableSampler.Stmt : Prop :=
  ∀ (A X : Type*) [MetricSpace A] [MeasurableSpace A] [BorelSpace A]
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (K : Kernel A X) [IsMarkovKernel K] (D : Set (A × X)),
    IsClosed D → (∀ a, K a {x | (a,x) ∈ D} = 1) →
    ∃ F : A × unitInterval → X, Measurable F ∧
      ∀ a, (volume : Measure unitInterval).map (fun u => F (a,u)) = K a ∧
        ∀ u, (a,F (a,u)) ∈ D

/-- Measurable completion of a projection of compact support. P2:L4701. -/
def ProbCompactCompletion.Stmt : Prop :=
  ∀ (A X : Type*) [MetricSpace A] [MeasurableSpace A] [BorelSpace A]
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (D : Set (A × X)), IsClosed D →
    ∃ f : (Prod.fst '' D) → X, Measurable f ∧ ∀ a, (a.val, f a) ∈ D

/-- Product posterior identity with a common boundary parameter. The individual
posterior kernels come from Mathlib Kernel.condKernel; this identity lets us
disintegrate sides and then faces given their sampled boundary. P2:L4604. -/
def ProbIndependentPosterior.Stmt : Prop :=
  ∀ (A I : Type*) [MeasurableSpace A] [Fintype I]
    (Y U : I → Type*) [∀ i, MeasurableSpace (Y i)] [∀ i, MeasurableSpace (U i)]
    (K : ∀ i, Kernel A (Y i)) [∀ i, IsMarkovKernel (K i)]
    (R : ∀ i, Kernel (A × Y i) (U i)) [∀ i, IsMarkovKernel (R i)]
    (P : Kernel A (∀ i, Y i)) [IsMarkovKernel P]
    (Q : Kernel (A × (∀ i, Y i)) (∀ i, U i)) [IsMarkovKernel Q],
    (∀ a, P a = Measure.pi (fun i => K i a)) →
    (∀ a y, Q (a,y) = Measure.pi (fun i => R i (a,y i))) →
    ∀ a, (Kernel.compProd P Q) a =
      (Measure.pi (fun i => (Kernel.compProd (K i) (R i)) a)).map
        (fun v => (fun i => (v i).1, fun i => (v i).2))

/-- Rejection proposal law, with fresh uniforms indexed by proposal number. -/
noncomputable def probProposalLaw {X : Type*} [MeasurableSpace X] (ν : Measure X) :
    Measure (ℕ → X × unitInterval) :=
  Measure.infinitePi (fun _ : ℕ => ν.prod (volume : Measure unitInterval))

/-- First-acceptance distribution and expected number of reached proposals.
P2:L5670–5674. Formulate the output via the disjoint first-acceptance events;
no choice of a first accepted draw on an infinite-rejection null event. -/
def ProbRejection.Stmt : Prop :=
  ∀ (X : Type*) [MeasurableSpace X] (ν : Measure X) [IsProbabilityMeasure ν]
    (f : X → ℝ) (C : ℝ), 1 ≤ C → Measurable f →
    (∀ x, 0 ≤ f x ∧ f x ≤ C) → (∫ x, f x ∂ν) = 1 →
    let μ := probProposalLaw ν
    let reached := fun k : ℕ => {z : ℕ → X × unitInterval |
      ∀ j < k, f (z j).1 / C < ((z j).2 : ℝ)}
    (∀ k, μ (reached k) = ENNReal.ofReal ((1 - 1/C)^k)) ∧
    (∑' k, μ (reached k)) = ENNReal.ofReal C ∧
    ∀ B : Set X, MeasurableSet B →
      (∑' k, μ (reached k ∩ {z | ((z k).2 : ℝ) ≤ f (z k).1 / C ∧ (z k).1 ∈ B})) =
        ν.withDensity (fun x => ENNReal.ofReal (f x)) B

/-- Moment of the reciprocal distance to a fresh threshold. Use the sum over
reached draws to bound the maximum in P2:L5674–5677. At equality the reciprocal
is infinite, a null event for a fresh uniform. -/
def ProbRejectionMargin.Stmt : Prop :=
  ∀ (s : ℝ), 0 < s → s < 1 →
    ∀ (t : ℝ), 0 ≤ t → t ≤ 1 →
      (∫⁻ u : unitInterval, (ENNReal.ofReal |(u : ℝ) - t|) ^ (-s) ∂volume) ≤
        ENNReal.ofReal (2 / (1-s))

/-- Uniform moment budget in one attempt, conditional on its fixed state.
P2:L5674–5677. Independence from the reached event gives the C factor. -/
def ProbReachedMargin.Stmt : Prop :=
  ∀ (X : Type*) [MeasurableSpace X] (ν : Measure X) [IsProbabilityMeasure ν]
    (f : X → ℝ) (C s : ℝ), 1 ≤ C → 0 < s → s < 1 →
    Measurable f → (∀ x, 0 ≤ f x ∧ f x ≤ C) → (∫ x, f x ∂ν) = 1 →
    let reached := fun k : ℕ => {z : ℕ → X × unitInterval |
      ∀ j < k, f (z j).1 / C < ((z j).2 : ℝ)}
    (∑' k, ∫⁻ z in reached k,
        (ENNReal.ofReal |((z k).2 : ℝ) - f (z k).1 / C|) ^ (-s) ∂probProposalLaw ν) ≤
      ENNReal.ofReal (2 * C / (1-s))

end SigmaModel

