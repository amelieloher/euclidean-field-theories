module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith

/-!
# Jensen's inequality for the exponential of a time integral

Paper `paper/phi44eps.tex`, line 5756: `𝔼[exp(-∫₀ᵗ (a' + c φ(s)²) ds)] ≥ exp(-t (a' + c 𝔼[φ(0)²]))` for a stationary process. The proof uses the tangent `e^z ≥ e^m (1 + z - m)` at the mean `m` and
Fubini's theorem, so the exponential itself is not integrated.
-/

public section

open MeasureTheory
open scoped NNReal

namespace Phi44Eps.Proofs.Correlation

/-- The mean of the time integral of `R(s)²` for a process with a constant second moment. -/
private theorem integral_time_sq {Z : Type*} [MeasurableSpace Z] {ν : Measure Z} [IsProbabilityMeasure ν] {R : ℝ≥0 → Z → ℝ} (hc : ∀ z, Continuous fun s => R s z)
    (hm : ∀ s, Measurable (R s)) {q : ℝ} (hi : ∀ s, Integrable (fun z => R s z ^ 2) ν) (hq : ∀ s, ∫ z, R s z ^ 2 ∂ν = q) (t : ℝ≥0) :
    Integrable (fun z => ∫ s in (0 : ℝ)..t, R s.toNNReal z ^ 2) ν ∧ ∫ z, (∫ s in (0 : ℝ)..t, R s.toNNReal z ^ 2) ∂ν = t * q := by
  let τ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) t)
  have hu : Measurable (Function.uncurry fun (s : ℝ) (z : Z) => R s.toNNReal z ^ 2) :=
    measurable_uncurry_of_continuous_of_measurable (fun z => ((hc z).comp continuous_real_toNNReal).pow 2) fun s => (hm _).pow_const 2
  have hF : Integrable (Function.uncurry fun (s : ℝ) (z : Z) => R s.toNNReal z ^ 2) (τ.prod ν) := by
    refine (integrable_prod_iff hu.aestronglyMeasurable).2 ⟨.of_forall fun s => hi s.toNNReal, ?_⟩
    have e : (fun s : ℝ => ∫ z, ‖Function.uncurry (fun (s : ℝ) (z : Z) => R s.toNNReal z ^ 2) (s, z)‖ ∂ν) = fun _ => q := by
      funext s
      simp only [Function.uncurry, Real.norm_of_nonneg (sq_nonneg _), hq]
    rw [e]
    exact integrable_const _
  simp only [intervalIntegral.integral_of_le (NNReal.coe_nonneg t)]
  refine ⟨hF.integral_prod_right, ?_⟩
  rw [← integral_integral_swap hF]
  simp only [hq, integral_const, smul_eq_mul]
  simp [τ]

/-- A function above `exp ∫₀ᵗ (a - c R(s)²) ds` has a mean above `exp (t (a - c 𝔼[R²]))`. -/
theorem exp_le_integral {Z : Type*} [MeasurableSpace Z] {ν : Measure Z} [IsProbabilityMeasure ν] {R : ℝ≥0 → Z → ℝ} (hc : ∀ z, Continuous fun s => R s z)
    (hm : ∀ s, Measurable (R s)) {q : ℝ} (hi : ∀ s, Integrable (fun z => R s z ^ 2) ν) (hq : ∀ s, ∫ z, R s z ^ 2 ∂ν = q) (t : ℝ≥0) (a c : ℝ)
    {G : Z → ℝ} (hG : Integrable G ν) (hle : ∀ z, Real.exp (∫ s in (0 : ℝ)..t, (a - c * R s.toNNReal z ^ 2)) ≤ G z) :
    Real.exp (t * (a - c * q)) ≤ ∫ z, G z ∂ν := by
  obtain ⟨h1, h2⟩ := integral_time_sq hc hm hi hq t
  set m : ℝ := t * (a - c * q) with hmdef
  have hz (z : Z) : ∫ s in (0 : ℝ)..t, (a - c * R s.toNNReal z ^ 2) = t * a - c * ∫ s in (0 : ℝ)..t, R s.toNNReal z ^ 2 := by
    have h : Continuous fun s : ℝ => R s.toNNReal z ^ 2 := ((hc z).comp continuous_real_toNNReal).pow 2
    rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _) ((h.const_mul c).intervalIntegrable _ _), intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, sub_zero, smul_eq_mul]
  have hlow : Integrable (fun z => Real.exp m * ((t * a - m + 1) - c * ∫ s in (0 : ℝ)..t, R s.toNNReal z ^ 2)) ν :=
    ((integrable_const _).sub (h1.const_mul c)).const_mul _
  have hval : ∫ z, Real.exp m * ((t * a - m + 1) - c * ∫ s in (0 : ℝ)..t, R s.toNNReal z ^ 2) ∂ν = Real.exp m := by
    rw [integral_const_mul, integral_sub (integrable_const _) (h1.const_mul c), integral_const_mul, h2]
    simp only [integral_const, probReal_univ, one_smul]
    rw [hmdef]
    ring
  rw [← hval]
  refine integral_mono hlow hG fun z => le_trans ?_ (hle z)
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((∫ s in (0 : ℝ)..t, (a - c * R s.toNNReal z ^ 2)) - m)) (Real.exp_pos m).le
  rw [← Real.exp_add, add_sub_cancel, hz] at h
  rw [hz]
  refine le_trans (le_of_eq ?_) h
  ring

end Phi44Eps.Proofs.Correlation
