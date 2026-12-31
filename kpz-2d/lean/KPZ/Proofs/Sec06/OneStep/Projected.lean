module

public import KPZ.Statements.Foundations.TorusMeasures
import KPZ.Proofs.Sec06.OneStep.Adjoint
import Mathlib.MeasureTheory.VectorMeasure.SetIntegral

/-! Working with periodic tests and projected signed position measures. -/

open MeasureTheory
open scoped ENNReal

namespace KPZ.OneStep

public theorem signedIntegral_map_bdd {A E : Type*} [MeasurableSpace A] [MeasurableSpace E]
    (ν : SignedMeasure A) {p : A → E} (hp : Measurable p) {f : E → ℝ} (hf : Measurable f)
    {B : ℝ} (hB : ∀ X, |f X| ≤ B) :
    integrateSigned (ν.map p) f = integrateSigned ν (fun X => f (p X)) :=
  VectorMeasure.integral_map hp hf.aestronglyMeasurable
    (signedIntegrable_bdd ν (hf.comp hp) fun X => hB (p X))

public theorem signedIntegral_bound {A : Type*} [MeasurableSpace A] (ν : SignedMeasure A)
    {f b : A → ℝ} (h : ∀ X, |f X| ≤ b X) :
    ENNReal.ofReal |integrateSigned ν f| ≤ ∫⁻ X, ENNReal.ofReal (b X) ∂ν.totalVariation := by
  unfold integrateSigned
  have hh : ‖ContinuousLinearMap.mul ℝ ℝ‖ₑ ≤ 1 := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_one.mpr (ContinuousLinearMap.opNorm_mul_le _ _)
  calc
    _ = ‖ν.integral f (ContinuousLinearMap.mul ℝ ℝ)‖ₑ := by
      exact (Real.enorm_eq_ofReal_abs _).symm
    _ ≤ ‖ContinuousLinearMap.mul ℝ ℝ‖ₑ * ∫⁻ x, ‖f x‖ₑ ∂ν.variation :=
      VectorMeasure.enorm_integral_le_lintegral_enorm
    _ ≤ _ := by
      rw [← SignedMeasure.totalVariation_eq_variation]
      simpa only [one_mul] using mul_le_mul' hh
        (lintegral_mono (μ := ν.totalVariation) fun x =>
          (Real.enorm_eq_ofReal_abs _).trans_le (ENNReal.ofReal_le_ofReal (h x)))

public theorem projection_test {l : ℝ≥0∞} (h5 : Foundations.ProjectedPositionVariation.Stmt)
    (hl : 1 ≤ l) (hlt : l < ⊤) {n : ℕ} {f : (Fin n → Plane) → ℝ}
    (hf : IsPeriodicTest l f) (X : Fin n → Plane) : f (projectPositions l X) = f X := by
  have hlat := (h5.1 l hl hlt n).2.2.2.1 X
  simpa only [add_sub_cancel] using (hf (X - projectPositions l X) hlat (projectPositions l X)).symm

public theorem projected_ext {l : ℝ≥0∞} (h5 : Foundations.ProjectedPositionVariation.Stmt)
    (hl : 1 ≤ l) (hlt : l < ⊤) {n : ℕ} {ν μ : PositionMeasures n}
    (hν : IsProjectedMeasure l ν) (hμ : IsProjectedMeasure l μ)
    (htest : ∀ f : (Fin n → Plane) → ℝ, Measurable f → IsPeriodicTest l f →
      (∀ X, |f X| ≤ 1) → integrateSigned ν f = integrateSigned μ f) : ν = μ := by
  classical
  let p := projectPositions l (n := n)
  obtain ⟨hp, _, hper, _⟩ := h5.1 l hl hlt n
  ext S hS
  have hs : MeasurableSet (p ⁻¹' S) := hp hS
  let f := (p ⁻¹' S).indicator (fun _ => (1 : ℝ))
  have hf : Measurable f := measurable_const.indicator hs
  have hfp : IsPeriodicTest l f := by
    intro β hβ X
    have hh : p (X + β) = p X := hper β hβ X
    change (if p (X + β) ∈ S then _ else _) = (if p X ∈ S then _ else _)
    rw [hh]
  have hb (X : Fin n → Plane) : |f X| ≤ 1 := by
    by_cases h : X ∈ p ⁻¹' S
    · rw [show f X = 1 from Set.indicator_of_mem h _, abs_one]
    · rw [show f X = 0 from Set.indicator_of_notMem h _, abs_zero]
      exact zero_le_one
  have hh := htest f hf hfp hb
  have hi (ρ : PositionMeasures n) : integrateSigned ρ f = ρ (p ⁻¹' S) := by
    let : IsFiniteMeasure ρ.variation := by
      rw [← SignedMeasure.totalVariation_eq_variation]
      infer_instance
    unfold integrateSigned f
    rw [VectorMeasure.integral_indicator_const 1 hs]
    exact one_mul _
  rw [hi, hi] at hh
  change ν.map p = ν at hν
  change μ.map p = μ at hμ
  rw [← hν, ← hμ, VectorMeasure.map_apply _ hp hS, VectorMeasure.map_apply _ hp hS]
  exact hh

end KPZ.OneStep
