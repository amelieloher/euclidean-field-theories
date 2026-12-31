module

public import Mathlib.InformationTheory.KullbackLeibler.Basic

/-!
# Relative entropy and a subprobability density

Auxiliary inequality for EntropyConditionalProduct, P2:L5346–5351.
-/

public section

open MeasureTheory InformationTheory
open scoped ENNReal

namespace SigmaModel.EntropyProduct

/-- A nonnegative density of mass at most one supplies a lower bound for the
integrated log-likelihood ratio when its logarithm is integrable under the changed law. -/
theorem integral_log_density_le_integral_llr {X : Type*} [MeasurableSpace X]
    (P Q : Measure X) [IsProbabilityMeasure P] [IsFiniteMeasure Q]
    (hP : P ≪ Q) (hllr : Integrable (llr P Q) P)
    (g : X → ℝ≥0∞) (hg : Measurable g) (hmass : (∫⁻ x, g x ∂Q) ≤ 1)
    (hpos : ∀ᵐ x ∂P, g x ≠ 0) (hint : Integrable (fun x => Real.log (g x).toReal) P) :
    (∫ x, Real.log (g x).toReal ∂P) ≤ (∫ x, llr P Q x ∂P) := by
  let R := Q.withDensity g
  have hmassR : R Set.univ ≤ 1 := by
    simpa only [R, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] using hmass
  let : IsFiniteMeasure R := ⟨hmassR.trans_lt ENNReal.one_lt_top⟩
  have hPR : P ≪ R := by
    intro s hs
    have he : ∀ᵐ x ∂R, x ∉ s := ae_iff.mpr (by simpa using hs)
    have he' := (ae_withDensity_iff hg).mp he
    have he'' : ∀ᵐ x ∂P, x ∉ s := by
      filter_upwards [hP he', hpos] with x hx hxp using hx hxp
    simpa using ae_iff.mp he''
  have hfin : ∀ᵐ x ∂P, g x < ∞ := hP (ae_lt_top hg (ne_top_of_le_ne_top ENNReal.one_ne_top hmass))
  have hchain : llr P R =ᵐ[P] fun x => llr P Q x - Real.log (g x).toReal := by
    filter_upwards [hP (Measure.rnDeriv_mul_rnDeriv (κ := Q) hPR),
      hP (Measure.rnDeriv_withDensity Q hg), hpos, hfin,
      Measure.rnDeriv_pos hPR, hPR (Measure.rnDeriv_lt_top P R)] with x hc hg' hp hf hr hrt
    change P.rnDeriv R x * R.rnDeriv Q x = P.rnDeriv Q x at hc
    change R.rnDeriv Q x = g x at hg'
    rw [hg'] at hc
    have hr' : (P.rnDeriv R x).toReal ≠ 0 :=
      ne_of_gt (ENNReal.toReal_pos hr.ne' hrt.ne)
    have hg'' : (g x).toReal ≠ 0 := ne_of_gt (ENNReal.toReal_pos hp hf.ne)
    simp only [llr, ← hc, ENNReal.toReal_mul, Real.log_mul hr' hg'']
    ring
  have hInt : Integrable (llr P R) P := (hllr.sub hint).congr hchain.symm
  have hnonneg := integral_llr_add_sub_measure_univ_nonneg hPR hInt
  rw [integral_congr_ae hchain, integral_sub hllr hint] at hnonneg
  have hRreal : R.real Set.univ ≤ 1 := by
    simpa only [measureReal_def, ENNReal.toReal_one] using
      ENNReal.toReal_mono ENNReal.one_ne_top hmassR
  rw [show P.real Set.univ = 1 from probReal_univ] at hnonneg
  linarith

end SigmaModel.EntropyProduct
