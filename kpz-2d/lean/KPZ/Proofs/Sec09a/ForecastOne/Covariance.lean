module

import KPZ.Proofs.Common.Covariance
public import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Orthogonal local tests for the forecast

The conditional centering and the Cauchy--Schwarz estimate (9.7) in the proof of Lemma 9.11,
for unit time steps as in Step 1.
-/

open MeasureTheory ProbabilityTheory

namespace KPZ.ForecastOne

private theorem centeredProduct {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {U V : Ω → ℝ} (hU : AEStronglyMeasurable[m] U P) (hV : Integrable V P)
    (hUV : Integrable (fun ω => U ω * V ω) P) (hz : condExp m P V =ᵐ[P] 0) :
    ∫ ω, U ω * V ω ∂P = 0 := by
  rw [← integral_condExp (f := fun ω => U ω * V ω) hm]
  have hzero : (U * condExp m P V) =ᵐ[P] (0 : Ω → ℝ) := by
    filter_upwards [hz] with ω hω
    simp only [Pi.mul_apply, hω, Pi.zero_apply, mul_zero]
  change (∫ ω, condExp m P (U * V) ω ∂P) = 0
  rw [integral_congr_ae ((condExp_mul_of_aestronglyMeasurable_left hU hUV hV).trans hzero)]
  exact integral_zero _ _

public theorem zeroProduct_of_condExp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {U V : Ω → ℝ} (hU : AEStronglyMeasurable[m] U P)
    (hU₂ : MemLp U 2 P) (hV₂ : MemLp V 2 P) (hz : condExp m P V =ᵐ[P] 0) :
    ∫ ω, U ω * V ω ∂P = 0 :=
  centeredProduct hm hU (hV₂.integrable one_le_two) (hU₂.integrable_mul hV₂) hz

public theorem sum_localTest_covariance {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Ω → ℝ} (hF : MemLp F 2 P)
    {V : ℕ → Ω → ℝ} {S : Finset ℕ} {B : ℝ}
    (hV : ∀ j ∈ S, MemLp (V j) 2 P)
    (hcenter : ∀ j ∈ S, ∫ ω, V j ω ∂P = 0)
    (horth : ∀ i ∈ S, ∀ j ∈ S, i < j → (∫ ω, V i ω * V j ω ∂P) = 0)
    (hsecond : ∀ j ∈ S, (∫ ω, V j ω ^ 2 ∂P) ≤ B) :
    (∑ j ∈ S, ∫ ω, F ω * V j ω ∂P) ≤
      Real.sqrt (variance F P) * Real.sqrt (S.card * B) := by
  let X : Ω → ℝ := ∑ j ∈ S, V j
  have hX : MemLp X 2 P := memLp_finsetSum' _ hV
  have hmean : ∫ ω, X ω ∂P = 0 := by
    simp only [X, Finset.sum_apply]
    rw [integral_finsetSum _ (fun j hj => (hV j hj).integrable one_le_two)]
    exact Finset.sum_eq_zero hcenter
  have hcross : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → covariance (V i) (V j) P = 0 := by
    intro i hi j hj hij
    rw [covariance_eq_sub (hV i hi) (hV j hj), hcenter i hi, hcenter j hj, mul_zero, sub_zero]
    rcases lt_or_gt_of_ne hij with h | h
    · exact horth i hi j hj h
    · simpa only [Pi.mul_apply, mul_comm] using horth j hj i hi h
  have hvar : variance X P ≤ S.card * B := by
    rw [variance_sum' hV, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [Finset.sum_eq_single_of_mem i hi (fun j hj hji => hcross i hi j hj hji.symm),
      covariance_self (hV i hi).aemeasurable, variance_eq_integral (hV i hi).aemeasurable,
      hcenter i hi]
    simpa only [sub_zero] using hsecond i hi
  have hsum : (∫ ω, F ω * X ω ∂P) = ∑ j ∈ S, ∫ ω, F ω * V j ω ∂P := by
    simp only [X, Finset.sum_apply, Finset.mul_sum]
    exact integral_finsetSum _ (fun j hj => hF.integrable_mul (hV j hj))
  rw [← hsum]
  exact (KPZ.integral_mul_le_stdDev hF hX hmean).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hvar) (Real.sqrt_nonneg _))

end KPZ.ForecastOne
