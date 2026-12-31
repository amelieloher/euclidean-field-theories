module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.WithDensity

/-! Finite product measure comparison for the ball argument, P2:L3933–3937. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace SigmaModel.BallPoincare

variable {I : Type*} [Fintype I] {E : I → Type*} [∀ i, MeasurableSpace (E i)]

/-- Coordinatewise comparison of finite product measures. -/
theorem pi_measure_mono {μ ν : ∀ i, Measure (E i)} (h : ∀ i, μ i ≤ ν i) :
    Measure.pi μ ≤ Measure.pi ν := by
  have ho : OuterMeasure.pi (fun i => (μ i).toOuterMeasure) ≤
      OuterMeasure.pi (fun i => (ν i).toOuterMeasure) := by
    rw [OuterMeasure.le_pi]
    intro s _
    exact (OuterMeasure.pi_pi_le _ _).trans (Finset.prod_le_prod fun i _ => h i (s i))
  refine Measure.le_iff.mpr fun s hs => ?_
  rw [Measure.pi, Measure.pi, toMeasure_apply _ _ hs,
    toMeasure_apply _ _ hs]
  exact ho s

/-- A common finite factor on each coordinate multiplies the product by its
power with exponent the number of coordinates. -/
theorem pi_measure_smul (μ : ∀ i, Measure (E i)) [∀ i, IsFiniteMeasure (μ i)]
    (a : ℝ≥0∞) (ha : a ≠ ∞) :
    Measure.pi (fun i => a • μ i) = a ^ Fintype.card I • Measure.pi μ := by
  let (i : I) : IsFiniteMeasure (a • μ i) :=
    ⟨by
      rw [Measure.smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ha.lt_top (measure_lt_top _ _)⟩
  apply Measure.pi_eq
  intro s hs
  rw [Measure.smul_apply, Measure.pi_pi]
  simp [Measure.smul_apply, Finset.prod_mul_distrib]

end SigmaModel.BallPoincare
