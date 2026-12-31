module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Moments of a log normalizer

The two instances of Jensen's inequality in the proof of Lemma 9.20 bound
the negative part with the prior and the positive part with the posterior.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.TiltProof

variable {E : Type} [MeasurableSpace E]

public theorem log_integral_neg_moment {μ : Measure E} [IsProbabilityMeasure μ]
    {F : E → ℝ} (hF : Measurable F) {p : ℝ} (hp : 1 ≤ p)
    {Z : ℝ≥0∞} (hZ : (∫⁻ x, ENNReal.ofReal (Real.exp (F x)) ∂μ) = Z)
    (hZ₀ : Z ≠ 0) (hZf : Z ≠ ⊤) :
    ENNReal.ofReal ((max (-Real.log Z.toReal) 0) ^ p) ≤
      ∫⁻ x, ENNReal.ofReal ((max (-F x) 0) ^ p) ∂μ := by
  by_cases hfin : (∫⁻ x, ENNReal.ofReal (max (-F x) 0 ^ p) ∂μ) = ⊤
  · rw [hfin]
    exact le_top
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  let G (x : E) := max (-F x) 0
  let B (x : E) := max (F x) 0
  have hG : Measurable G := hF.neg.max measurable_const
  have hB : Measurable B := hF.max measurable_const
  have hGp : Integrable (fun x => G x ^ p) μ :=
    ⟨(hG.pow_const p).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => Real.rpow_nonneg
        (le_max_right _ _) _)).mpr (lt_top_iff_ne_top.mpr hfin)⟩
  have hExp : Integrable (fun x => Real.exp (F x)) μ :=
    ⟨hF.exp.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall fun _ => (Real.exp_pos _).le)).mpr (hZ ▸ hZf.lt_top)⟩
  have hGi : Integrable G μ := by
    refine ((integrable_const 1).add hGp).mono' hG.aestronglyMeasurable ?_
    apply Eventually.of_forall
    intro x
    have hg : 0 ≤ G x := le_max_right _ _
    rw [Real.norm_eq_abs, abs_of_nonneg hg]
    rcases le_total (G x) 1 with h | h
    · exact h.trans (le_add_of_nonneg_right (Real.rpow_nonneg hg _))
    · have h' := Real.rpow_le_rpow_of_exponent_le h hp
      rw [Real.rpow_one] at h'
      exact h'.trans (le_add_of_nonneg_left zero_le_one)
  have hBi : Integrable B μ := by
    refine hExp.mono' hB.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
      (Real.exp_pos _).le
  have hFi : Integrable F μ := by
    refine (hBi.sub hGi).congr (Eventually.of_forall fun x => ?_)
    change max (F x) 0 - max (-F x) 0 = F x
    rcases le_total 0 (F x) with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
  have hExpMean := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn
    isClosed_univ (Eventually.of_forall fun _ => mem_univ _) hFi hExp
  have hExpInt : (∫ x, Real.exp (F x) ∂μ) = Z.toReal := by
    rw [← hZ, ← ofReal_integral_eq_lintegral_ofReal hExp
      (Eventually.of_forall fun _ => (Real.exp_pos _).le),
      ENNReal.toReal_ofReal (integral_nonneg fun _ => (Real.exp_pos _).le)]
  rw [hExpInt] at hExpMean
  have hMean := (Real.le_log_iff_exp_le (ENNReal.toReal_pos hZ₀ hZf)).2 hExpMean
  have hneg : max (-Real.log Z.toReal) 0 ≤ ∫ x, G x ∂μ := by
    apply max_le
    · calc
        _ ≤ -(∫ x, F x ∂μ) := neg_le_neg hMean
        _ = ∫ x, -F x ∂μ := (integral_neg F).symm
        _ ≤ _ := integral_mono hFi.neg hGi (fun _ => le_max_left _ _)
    · exact integral_nonneg (fun _ => le_max_right _ _)
  have hJ := (convexOn_rpow hp).map_integral_le
    (Real.continuous_rpow_const hp₀.le).continuousOn isClosed_Ici
    (Eventually.of_forall fun x => show G x ∈ Ici (0 : ℝ) from le_max_right _ _) hGi hGp
  rw [← ofReal_integral_eq_lintegral_ofReal hGp
    (Eventually.of_forall fun _ => Real.rpow_nonneg (le_max_right _ _) _)]
  exact ENNReal.ofReal_le_ofReal ((Real.rpow_le_rpow (le_max_right _ _) hneg hp₀.le).trans hJ)

public theorem log_integral_pos_moment {μ : Measure E} [IsProbabilityMeasure μ]
    {F : E → ℝ} (hF : Measurable F) {p : ℝ} (hp : 1 ≤ p)
    {Z : ℝ≥0∞} (hZ : (∫⁻ x, ENNReal.ofReal (Real.exp (F x)) ∂μ) = Z)
    (hZ₀ : Z ≠ 0) (hZf : Z ≠ ⊤) :
    ENNReal.ofReal ((max (Real.log Z.toReal) 0) ^ p) ≤
      (∫⁻ x, ENNReal.ofReal (Real.exp (F x)) *
        ENNReal.ofReal ((max (F x) 0) ^ p) ∂μ) / Z := by
  let W (x : E) := ENNReal.ofReal (Real.exp (F x))
  let ρ := μ.withDensity (fun x => Z⁻¹ * W x)
  have hW : Measurable W := ENNReal.measurable_ofReal.comp hF.exp
  have hρ : Measurable (fun x => Z⁻¹ * W x) := measurable_const.mul hW
  have : IsProbabilityMeasure ρ := by
    constructor
    dsimp only [ρ]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_const_mul _ hW, show (∫⁻ x, W x ∂μ) = Z from hZ,
      ENNReal.inv_mul_cancel hZ₀ hZf]
  have hproduct (x : E) : W x * ENNReal.ofReal (Real.exp (-F x)) = 1 := by
    dsimp only [W]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero, ENNReal.ofReal_one]
  have huntilt : (∫⁻ x, ENNReal.ofReal (Real.exp (-F x)) ∂ρ) = Z⁻¹ := by
    dsimp only [ρ]
    have hm : Measurable (fun x => ENNReal.ofReal (Real.exp (-F x))) :=
      ENNReal.measurable_ofReal.comp hF.neg.exp
    rw [lintegral_withDensity_eq_lintegral_mul _ hρ hm]
    simp only [Pi.mul_apply, mul_assoc, hproduct, mul_one]
    rw [lintegral_const, measure_univ, mul_one]
  have key := log_integral_neg_moment hF.neg hp huntilt (ENNReal.inv_ne_zero.2 hZf)
    (ENNReal.inv_ne_top.2 hZ₀)
  simp only [ENNReal.toReal_inv, Real.log_inv, Pi.neg_apply, neg_neg] at key
  dsimp only [ρ] at key
  have hm : Measurable (fun x => ENNReal.ofReal (max (F x) 0 ^ p)) :=
    ENNReal.measurable_ofReal.comp ((hF.max measurable_const).pow_const p)
  rw [lintegral_withDensity_eq_lintegral_mul _ hρ hm] at key
  simp only [Pi.mul_apply, mul_assoc] at key
  rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hZ₀), ← ENNReal.div_eq_inv_mul] at key
  exact key

end KPZ.TiltProof
