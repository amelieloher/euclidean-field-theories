module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Mean: Jensen's inequality for the exponential

`exp(∫ f dμ) ≤ ∫ exp f dμ` for a probability measure `μ` and a bounded measurable `f`: the entropy inequality of the note
(`∫φ log φ ≥ 0`) in the form used, from `e^x ≥ e^c (1 + x - c)`.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace YMFlow.M1.Mean

theorem exp_integral_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → ℝ} (hf : Integrable f μ) (hef : Integrable (fun x => Real.exp (f x)) μ) :
    Real.exp (∫ x, f x ∂μ) ≤ ∫ x, Real.exp (f x) ∂μ := by
  set c := ∫ x, f x ∂μ with hc
  have h1 : ∀ x, Real.exp c * (1 + (f x - c)) ≤ Real.exp (f x) := fun x => by
    have := Real.add_one_le_exp (f x - c)
    have e : Real.exp (f x) = Real.exp c * Real.exp (f x - c) := by
      rw [← Real.exp_add]; ring_nf
    rw [e]
    exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos c).le
  have hi : Integrable (fun x => Real.exp c * (1 + (f x - c))) μ :=
    (((integrable_const (1 : ℝ)).add (hf.sub (integrable_const c))).const_mul _)
  have h2 := integral_mono hi hef h1
  have h3 : ∫ x, Real.exp c * (1 + (f x - c)) ∂μ = Real.exp c := by
    have e : ∫ x, (1 + (f x - c)) ∂μ = 1 + (∫ x, f x ∂μ - c) := by
      have hI : Integrable (fun x => f x - c) μ := hf.sub (integrable_const c)
      rw [integral_add (integrable_const _) hI, integral_sub hf (integrable_const c)]
      simp
    rw [integral_const_mul, e, ← hc]
    ring
  linarith

end YMFlow.M1.Mean
