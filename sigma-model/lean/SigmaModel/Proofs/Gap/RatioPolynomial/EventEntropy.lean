module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio

/-!
# Entropy bound for a rare event

Target: `GapRatioPolynomial`, the binary entropy step at P2:L6028–6031.
If `ν E ≤ exp (-s)` then `s * μ E ≤ KL(μ ‖ ν) + log 2`.
-/

public section

open MeasureTheory InformationTheory Real
open scoped ENNReal

namespace SigmaModel.GapRatioPolynomial

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A rare event for `ν` is rare for `μ`, up to the relative entropy. -/
theorem mul_measureReal_le_klDiv_add_log_two (μ ν : Measure Ω) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {E : Set Ω} (hE : MeasurableSet E) {s H : ℝ} (hH : 0 ≤ H)
    (hKL : klDiv μ ν ≤ ENNReal.ofReal H) (hν : ν E ≤ ENNReal.ofReal (exp (-s))) :
    s * μ.real E ≤ H + log 2 := by
  have htop : klDiv μ ν ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hKL
  obtain ⟨hac, hint⟩ := klDiv_ne_top_iff.mp htop
  set f : Ω → ℝ := E.indicator fun _ => s with hf
  have hfμ : Integrable f μ := (integrable_const s).indicator hE
  have hexp : (fun x => exp (f x)) = fun x => 1 + E.indicator (fun _ => exp s - 1) x := by
    funext x
    by_cases hx : x ∈ E <;> simp [hf, hx]
  have hi : Integrable (E.indicator fun _ => exp s - 1) ν := (integrable_const _).indicator hE
  have hfν : Integrable (fun x => exp (f x)) ν := by
    rw [hexp]
    exact (integrable_const 1).add hi
  have hZ : ∫ x, exp (f x) ∂ν = 1 + ν.real E * (exp s - 1) := by
    rw [hexp, integral_add (integrable_const 1) hi, integral_indicator_const _ hE]
    simp
  have hνr : ν.real E ≤ exp (-s) := ENNReal.toReal_le_of_le_ofReal (exp_pos _).le hν
  have hZ2 : ∫ x, exp (f x) ∂ν ≤ 2 := by
    have h1 : ν.real E * exp s ≤ 1 := by
      refine (mul_le_mul_of_nonneg_right hνr (exp_pos s).le).trans ?_
      rw [← exp_add, neg_add_cancel, exp_zero]
    have h2 : (0 : ℝ) ≤ ν.real E := measureReal_nonneg
    rw [hZ]
    nlinarith
  have hlog : log (∫ x, exp (f x) ∂ν) ≤ log 2 :=
    log_le_log (integral_exp_pos hfν) hZ2
  have : IsProbabilityMeasure (ν.tilted f) := isProbabilityMeasure_tilted hfν
  have hac' : μ ≪ ν.tilted f := hac.trans (absolutelyContinuous_tilted hfν)
  have h0 : 0 ≤ ∫ x, llr μ (ν.tilted f) x ∂μ := by
    have h := integral_llr_add_sub_measure_univ_nonneg hac'
      (integrable_llr_tilted_right hac hfμ hint hfν)
    simpa using h
  rw [integral_llr_tilted_right hac hfμ hfν hint] at h0
  have hfint : ∫ x, f x ∂μ = s * μ.real E := by
    rw [hf, integral_indicator_const _ hE, smul_eq_mul, mul_comm]
  have hKLr : ∫ x, llr μ ν x ∂μ ≤ H := by
    have h := ENNReal.toReal_le_of_le_ofReal hH hKL
    rwa [toReal_klDiv_of_measure_eq hac (by simp)] at h
  linarith

end SigmaModel.GapRatioPolynomial
