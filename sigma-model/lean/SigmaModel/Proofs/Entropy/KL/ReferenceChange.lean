module

public import SigmaModel.Proofs.Entropy.KL.Variational
public import SigmaModel.Proofs.Entropy.KL.VariationalApprox

/-!
# Changing the reference law (P2:L5342, L5346–5350)
Measure domination bounds the difference of log moment-generating functions.
The reverse variational inequality then gives the entropy bound.
-/

public section

open MeasureTheory InformationTheory
open scoped ENNReal

namespace SigmaModel

private theorem log_exp_integral_le {X : Type*} [MeasurableSpace X]
    (ν ξ : Measure X) [IsProbabilityMeasure ν] [IsProbabilityMeasure ξ]
    (a : ℝ) (hdom : ν ≤ ENNReal.ofReal (Real.exp a) • ξ)
    (f : X → ℝ) (M : ℝ) (hf : Measurable f) (hM : ∀ x, |f x| ≤ M) :
    Real.log (∫ x, Real.exp (f x) ∂ν) ≤ a + Real.log (∫ x, Real.exp (f x) ∂ξ) := by
  have hupper x := (le_abs_self (f x)).trans (hM x)
  have hν := EntropyKL.integrable_exp_bounded ν hf hupper
  have hξ := EntropyKL.integrable_exp_bounded ξ hf hupper
  have hi : Integrable (fun x => Real.exp (f x)) (ENNReal.ofReal (Real.exp a) • ξ) :=
    hξ.smul_measure ENNReal.ofReal_ne_top
  have h := integral_mono_measure hdom
    (Filter.Eventually.of_forall fun x => (Real.exp_pos (f x)).le) hi
  rw [integral_smul_measure, ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul] at h
  have hl := Real.log_le_log (integral_exp_pos hν) h
  rw [Real.log_mul (Real.exp_pos _).ne' (integral_exp_pos hξ).ne', Real.log_exp] at hl
  exact hl

theorem EntropyReferenceChange.proof : EntropyReferenceChange.Stmt := by
  intro X _ μ ν ξ _ _ _ a ha hdom
  by_cases hkl : klDiv μ ν = ∞
  · simp [hkl]
  by_contra! h
  obtain ⟨f, M, hf, hb, htest⟩ :=
    EntropyVariationalApprox.proof X μ ξ _ h
  have hvariational := EntropyKL.variational μ ν hkl f M hf hb
  have hlog := log_exp_integral_le ν ξ a hdom f M hf hb
  have hreal : (∫ x, f x ∂μ) - Real.log (∫ x, Real.exp (f x) ∂ξ) ≤
      (klDiv μ ν).toReal + a := by linarith
  have hbound := ENNReal.ofReal_le_ofReal hreal
  rw [ENNReal.ofReal_add ENNReal.toReal_nonneg ha, ENNReal.ofReal_toReal hkl] at hbound
  exact (not_lt_of_ge hbound) htest

end SigmaModel
