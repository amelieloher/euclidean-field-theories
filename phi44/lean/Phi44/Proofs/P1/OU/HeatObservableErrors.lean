module

public import Phi44.Proofs.P1.OU.SampledBracket
public import Phi44.Proofs.P1.OU.CharacteristicError
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# L¹ and characteristic errors for the slow observations

The Gibbs L² estimates transfer to mean absolute errors of real
observables under the one-time law. The characteristic function of
their sum is Lipschitz in the sum of those errors.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Phi44.Proofs

/-- On a probability space the mean absolute real part is at most
the L² norm of the complex function. -/
public theorem ou_integral_abs_re_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Ω → ℂ} (hF : MemLp F 2 P) :
    Integrable (fun z => (F z).re) P ∧ (∫ z, |(F z).re| ∂P) ≤ lpNorm F 2 P := by
  have h₁ := hF.mono_exponent (show (1 : ℝ≥0∞) ≤ 2 by norm_num)
  have h₁' : Integrable F P := memLp_one_iff_integrable.mp h₁
  refine ⟨Complex.reCLM.integrable_comp h₁', ?_⟩
  have hR : Integrable (fun z => |(F z).re|) P := (Complex.reCLM.integrable_comp h₁').abs
  refine (integral_mono hR h₁'.norm fun z => Complex.abs_re_le_norm (F z)).trans ?_
  rw [← lpNorm_one_eq_integral_norm hF.aestronglyMeasurable, ← toReal_eLpNorm, ← toReal_eLpNorm]
  exact ENNReal.toReal_mono hF.eLpNorm_ne_top (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num))

variable {L : ℕ} [NeZero L]

/-- At fixed coefficients the smooth normalized response sum agrees
almost everywhere with the sum used in the response estimates. -/
public theorem ou_normalized_smooth_sum_ae
    (μ : Measure (TorusField L)) (J : Finset (TorusSite L)) (c : TorusSite L → ℂ)
    (F Z : TorusSite L → TorusField L → ℂ)
    (hF : ∀ j ∈ J, F j =ᵐ[μ] fun z => Z j z / (responseCoeff μ (wave j) (Z j) : ℂ)) :
    (fun z => ∑ j ∈ J, c j * F j z) =ᵐ[μ]
      fun z => ∑ j ∈ J, c j / (responseCoeff μ (wave j) (Z j) : ℂ) * Z j z := by
  have h : ∀ᵐ z ∂μ, ∀ j ∈ J, F j z = Z j z / (responseCoeff μ (wave j) (Z j) : ℂ) :=
    (eventually_all_finset J).mpr hF
  filter_upwards [h] with z hz
  exact Finset.sum_congr rfl fun j hj => by rw [hz j hj]; simp only [div_eq_mul_inv]; ring

/-- An observation obtained by drawing from a given law has the same
mean absolute real-part error as the corresponding Gibbs observable. -/
public theorem ou_observation_abs_re_le
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} {μ : Measure E} [IsProbabilityMeasure μ]
    {X : Ω → E} (hX : HasLaw X μ P) {F : E → ℂ} (hF : MemLp F 2 μ) :
    Integrable (fun w => (F (X w)).re) P ∧
      (∫ w, |(F (X w)).re| ∂P) ≤ lpNorm F 2 μ := by
  obtain ⟨hi, h⟩ := ou_integral_abs_re_le hF
  have hm := hi
  rw [← hX.map_eq] at hm
  refine ⟨hm.comp_aemeasurable hX.aemeasurable, ?_⟩
  rw [← integral_map hX.aemeasurable hm.abs.aestronglyMeasurable, hX.map_eq]
  exact h

omit [NeZero L] in
/-- The characteristic function of the observation sum can be
estimated using mean absolute errors of its summands. -/
public theorem ou_characteristic_sum_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {ι : Type*} (J : Finset ι) (X Y : ι → Ω → ℝ)
    (hX : ∀ j ∈ J, AEStronglyMeasurable (X j) P) (hY : ∀ j ∈ J, AEStronglyMeasurable (Y j) P)
    (hDiff : ∀ j ∈ J, Integrable (fun w => X j w - Y j w) P)
    (δ : ι → ℝ) (hδ : ∀ j ∈ J, (∫ w, |X j w - Y j w| ∂P) ≤ δ j) :
    ‖(∫ w, Complex.exp (((∑ j ∈ J, X j w : ℝ) : ℂ) * Complex.I) ∂P) -
      ∫ w, Complex.exp (((∑ j ∈ J, Y j w : ℝ) : ℂ) * Complex.I) ∂P‖ ≤ ∑ j ∈ J, δ j := by
  have he (w : Ω) : (∑ j ∈ J, X j w) - ∑ j ∈ J, Y j w = ∑ j ∈ J, (X j w - Y j w) :=
    (Finset.sum_sub_distrib ..).symm
  have hInt : Integrable (fun w => (∑ j ∈ J, X j w) - ∑ j ∈ J, Y j w) P := by
    simp_rw [he]
    exact integrable_finsetSum J hDiff
  refine (ou_characteristic_replacement_le (Finset.aestronglyMeasurable_fun_sum J hX)
    (Finset.aestronglyMeasurable_fun_sum J hY) hInt).trans ?_
  have hi := integrable_finsetSum J (fun j hj => (hDiff j hj).abs)
  refine (integral_mono hInt.abs hi (fun w => ?_)).trans ?_
  · simpa only [he, Real.norm_eq_abs] using norm_sum_le J fun j => X j w - Y j w
  · rw [integral_finsetSum _ (fun j hj => (hDiff j hj).abs)]
    exact Finset.sum_le_sum hδ

end Phi44.Proofs
