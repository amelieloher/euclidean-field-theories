module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.UniformSpace.CompactConvergence

/-! # Compactness, continuous versions and moments of the Section 11 limits -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace KPZ.Foundations

/-- The weighted compact-open metric used in Step 2 of the proof of Theorem 11.1. Closed members of
a compact exhaustion give the compact-convergence uniformity. This formulation also allows
the product of closed spatial disks for the two-ended slices. -/
def WeightedCompactOpenMetric.Stmt : Prop :=
  ∀ (E : Type) [TopologicalSpace E] [LocallyCompactSpace E] [T2Space E]
    (K : CompactExhaustion E),
    ∃ m : MetricSpace C(E, ℝ), m.toUniformSpace = (inferInstance : UniformSpace C(E, ℝ)) ∧
      ∀ f g, @dist C(E, ℝ) m.toDist f g =
        ∑' j : ℕ, (1 / 2 : ℝ) ^ (j + 1) * min 1 (⨆ x : K j, |f x - g x|)

/-- Tightness of compact-open spatial slice laws from tight origin values and vanishing
asymptotic moduli on each closed ball (Step 2 of the proof of Theorem 11.1).
A product of planes with its product norm covers the two-ended case. The tail estimates
are stated with eventual quantifiers so the two limits in the paper have the same order. -/
def TightOfModulus.Stmt : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    (μ : ℕ → ProbabilityMeasure C(E, ℝ)),
    (∀ ε : ℝ≥0∞, 0 < ε → ∃ R : ℝ, ∀ᶠ n in atTop,
      (μ n : Measure C(E, ℝ)) {f | R < |f 0|} ≤ ε) →
    (∀ (M : ℕ) (u : ℝ) (ε : ℝ≥0∞), 0 < u → 0 < ε →
      ∃ δ > (0 : ℝ), ∀ᶠ n in atTop,
        (μ n : Measure C(E, ℝ)) {f | ∃ x ∈ Metric.closedBall (0 : E) (M + 1 : ℝ),
          ∃ y ∈ Metric.closedBall (0 : E) (M + 1 : ℝ),
            dist x y ≤ δ ∧ u < |f x - f y|} ≤ ε) →
    IsTightMeasureSet (range fun n => (μ n : Measure C(E, ℝ)))

/-- Extract and realize a consistent limit at all finite lists
(Step 2 of the proof of Theorem 11.1). Each coordinate has tight laws and can be
approximated by a sequence of coordinates from the countable set, in asymptotic mean
of the truncated same-sample distance. The index set can be a sum of the time-pair
and single-time domains, with the spatial slice state space padded to a common product. -/
def FiniteListLimits.Stmt : Prop :=
  ∀ (ι E : Type) [MetricSpace E] [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    (Ω : ℕ → Type) [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)] (X : ∀ n, Ω n → ι → E),
    (∀ n i, Measurable (fun ω => X n ω i)) →
    (∀ i, IsTightMeasureSet (range fun n => (P n).map (fun ω => X n ω i))) →
    ∀ D : Set ι, D.Countable →
    (∀ i, ∃ j : ℕ → D, ∀ ε : ℝ, 0 < ε → ∀ᶠ a in atTop, ∀ᶠ n in atTop,
      (∫ ω, min 1 (dist (X n ω i) (X n ω (j a))) ∂P n) ≤ ε) →
    ∃ (φ : ℕ → ℕ), StrictMono φ ∧
      ∃ (ν : Measure (ι → E)) (_ : IsProbabilityMeasure ν),
        ∀ (k : ℕ) (i : Fin k → ι),
          TendstoInDistribution (fun n ω j => X (φ n) ω (i j)) atTop
            (fun ω j => ω (i j)) (fun n => P (φ n)) ν

/-- Local Kolmogorov–Chentsov on an open Euclidean domain (Step 2 of the proof of Theorem 11.1).
The moment estimate can use constants local to each parameter point. This covers the
open ordered-time domain and the whole line, with values in spatial slice spaces. -/
def ContinuousModificationOnOpen.Stmt : Prop :=
  ∀ (k : ℕ) (D : Set (Fin k → ℝ)), IsOpen D →
  ∀ (E : Type) [MetricSpace E] [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] [Nonempty E]
    (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : D → Ω → E), (∀ t, Measurable (X t)) →
    (∀ a : D, ∃ (ρ p q M : ℝ), 0 < ρ ∧ 0 < p ∧ 0 < q ∧ 0 ≤ M ∧
      ∀ s t : D, dist (s : Fin k → ℝ) a < ρ → dist (t : Fin k → ℝ) a < ρ →
        (∫⁻ ω, edist (X s ω) (X t ω) ^ p ∂P) ≤
          ENNReal.ofReal (M * dist (s : Fin k → ℝ) t ^ ((k : ℝ) + q))) →
    ∃ Y : Ω → C(D, E), Measurable Y ∧ ∀ t, (fun ω => Y ω t) =ᵐ[P] X t

/-- A uniformly bounded moment of order strictly greater than two gives convergence of
the first two moments under convergence in law (the proof of Proposition 11.3).
The conclusion includes square integrability of the limit and eventual square
integrability of the prelimit. -/
def FirstTwoMomentsConverge.Stmt : Prop :=
  ∀ (p C : ℝ), 2 < p → 0 ≤ C →
  ∀ (Ω : ℕ → Type) [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)]
    (Ω' : Type) [MeasurableSpace Ω'] (Q : Measure Ω') [IsProbabilityMeasure Q]
    (X : ∀ n, Ω n → ℝ) (Y : Ω' → ℝ),
    TendstoInDistribution X atTop Y P Q →
    (∀ᶠ n in atTop, ∫⁻ ω, ENNReal.ofReal (|X n ω| ^ p) ∂P n ≤ ENNReal.ofReal C) →
    MemLp Y 2 Q ∧ (∀ᶠ n in atTop, MemLp (X n) 2 (P n)) ∧
      Tendsto (fun n => ∫ ω, X n ω ∂P n) atTop (𝓝 (∫ ω, Y ω ∂Q)) ∧
      Tendsto (fun n => ∫ ω, X n ω ^ 2 ∂P n) atTop (𝓝 (∫ ω, Y ω ^ 2 ∂Q))

end KPZ.Foundations
