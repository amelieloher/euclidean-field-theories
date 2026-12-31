module

public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Kernel.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# b.hist.jump
P2:L2054–2087. Bounded discrete-time uniformization and centred inverse.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel

/-- Complete a subprobability jump kernel with holding. -/
noncomputable def probHoldKernel {S : Type*} [MeasurableSpace S]
    (jump : Kernel S S) : Kernel S S := by
  refine ⟨fun x => jump x + (1 - jump x Set.univ) • Measure.dirac x, ?_⟩
  apply Measure.measurable_of_measurable_coe
  intro A hA
  simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
  have hm := (Measure.measurable_coe hA).comp jump.measurable
  have ht := (Measure.measurable_coe MeasurableSet.univ).comp jump.measurable
  have hd : Measurable fun x : S => Measure.dirac x A := by
    have hdet := (Measure.measurable_coe hA).comp
      (Kernel.deterministic (id : S → S) measurable_id).measurable
    change Measurable (fun x : S => (Kernel.deterministic id measurable_id) x A) at hdet
    simpa only [Kernel.deterministic_apply, id_eq] using hdet
  exact hm.add ((measurable_const.sub ht).mul hd)

/-- Uniformization retains the stationary measure under incoming/outgoing balance.
P2:L2054–2058, L2082. -/
def ProbJumpHolding.Stmt : Prop :=
  ∀ (S : Type*) [MeasurableSpace S] (jump : Kernel S S) (μ : Measure S)
    [IsProbabilityMeasure μ], (∀ x, jump x Set.univ ≤ 1) →
    μ.bind jump = μ.withDensity (fun x => jump x Set.univ) →
    IsMarkovKernel (probHoldKernel jump) ∧ μ.bind (probHoldKernel jump) = μ

/-- Iterated Markov expectation, including a fixed external parameter. -/
noncomputable def probMarkovIterate {A S : Type*} [MeasurableSpace A] [MeasurableSpace S]
    (P : Kernel (A × S) S) (f : A × S → ℝ) : ℕ → A × S → ℝ
  | 0 => f
  | k+1 => fun z => ∫ y, probMarkovIterate P f k (z.1,y) ∂P z

/-- Joint measurability of the discrete resolvent series with a fixed parameter.
P2:L2087. Summability is supplied by the next statement. -/
def ProbJumpSeriesMeasurable.Stmt : Prop :=
  ∀ (A S : Type*) [MeasurableSpace A] [MeasurableSpace S]
    (P : Kernel (A × S) S) [IsMarkovKernel P] (f : A × S → ℝ),
    Measurable f → (∀ z, Summable (fun k => probMarkovIterate P f k z)) →
    Measurable (fun z => ∑' k, probMarkovIterate P f k z)

/-- Uniform inverse from a contraction on edge differences and a bound on
weighted removal-path lengths. D may depend on volume, the edge estimate does not.
P2:L2082–2087. Use the discrete generator (P-I)/ε in place of a continuous
semigroup. The stated contraction is proved by the insertion/removal identity. -/
def ProbJumpInverse.Stmt : Prop :=
  ∀ (S : Type*) [MeasurableSpace S] (P : Kernel S S) [IsMarkovKernel P]
    (μ : Measure S) [IsProbabilityMeasure μ] (w : S → S → ℝ)
    (adj : S → S → Prop) (ε D : ℝ), 0 < ε → ε ≤ 1 → 0 ≤ D →
    μ.bind P = μ →
    (∀ x y, adj x y → 0 < w x y) →
    (∀ (f : S → ℝ) (C : ℝ), 0 ≤ C →
      (∀ x y, adj x y → |f x - f y| ≤ C * w x y) →
      ∀ x y, |f x - f y| ≤ C * D) →
    (∀ (f : S → ℝ) (C : ℝ), 0 ≤ C → Measurable f → (∃ M, ∀ x, |f x| ≤ M) →
      (∀ x y, adj x y → |f x - f y| ≤ C * w x y) →
      ∀ x y, adj x y →
        |(∫ z, f z ∂P x) - (∫ z, f z ∂P y)| ≤ (1-ε/2) * C * w x y) →
    ∀ (f : S → ℝ) (C : ℝ), 0 ≤ C → Measurable f → (∃ M, ∀ x, |f x| ≤ M) →
      (∀ x y, adj x y → |f x - f y| ≤ C * w x y) →
      let P' := P.comap (Prod.snd : Unit × S → S) measurable_snd
      let f' := fun z : Unit × S => f z.2 - ∫ y, f y ∂μ
      ∃ g : S → ℝ, Measurable g ∧ (∀ x, |g x| ≤ 2 * C * D) ∧
        (∀ x, Summable (fun k => ε * probMarkovIterate P' f' k ((),x)) ∧
          g x = ∑' k, ε * probMarkovIterate P' f' k ((),x)) ∧
        (∫ x, g x ∂μ) = 0 ∧
        (∀ x, g x - (∫ y, g y ∂P x) = ε * (f x - ∫ y, f y ∂μ)) ∧
        (∀ x y, adj x y → |g x - g y| ≤ 2 * C * w x y)

end SigmaModel
