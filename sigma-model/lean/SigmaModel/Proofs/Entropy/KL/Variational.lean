module

public import SigmaModel.Statements.Entropy.Relative
public import SigmaModel.Proofs.Entropy.KL.BoundedTests

/-!
# Gibbs variational inequality (P2:L5355, L5569)

Use the probability law obtained by exponential tilting and Gibbs' inequality.
-/

public section

open MeasureTheory InformationTheory
open scoped ENNReal

namespace SigmaModel

namespace EntropyKL

theorem variational {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hkl : klDiv μ ν ≠ ∞) (f : X → ℝ) (M : ℝ)
    (hf : Measurable f) (hM : ∀ x, |f x| ≤ M) :
    (∫ x, f x ∂μ) ≤ (klDiv μ ν).toReal + Real.log (∫ x, Real.exp (f x) ∂ν) := by
  obtain ⟨hac, hi⟩ := klDiv_ne_top_iff.mp hkl
  have hfμ := integrable_bounded μ hf hM
  have hfν := integrable_exp_bounded ν hf (fun x => (le_abs_self _).trans (hM x))
  let := isProbabilityMeasure_tilted hfν
  have hact := hac.trans (absolutelyContinuous_tilted hfν)
  have hit := integrable_llr_tilted_right hac hfμ hi hfν
  have h := integral_llr_add_sub_measure_univ_nonneg hact hit
  rw [integral_llr_tilted_right hac hfμ hfν hi] at h
  rw [toReal_klDiv hac hi]
  simp only [probReal_univ, add_sub_cancel_right] at h ⊢
  linarith

end EntropyKL

theorem EntropyVariational.proof : EntropyVariational.Stmt := by
  intro X _ μ ν _ _ hkl f M hf hM
  exact EntropyKL.variational μ ν hkl f M hf hM

end SigmaModel

