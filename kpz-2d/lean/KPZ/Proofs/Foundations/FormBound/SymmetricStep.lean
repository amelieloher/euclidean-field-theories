module

public import KPZ.Proofs.Foundations.FormBound.HeatRepresentation
public import Mathlib.MeasureTheory.Function.L2Space
import KPZ.Proofs.Foundations.FormBound.Bessel
import KPZ.Proofs.Foundations.FormBound.Cutoff
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The quadratic estimate for a symmetric heat step

A free half step of variance t / 2 dissipates at least t / 2 times the
gradient square of the averaged function. The form inequality compensates the
potential contribution to the quadratic estimate for the split step.
-/

open MeasureTheory ProbabilityTheory
open KPZ.Ehrhard (shiftAverage)
open KPZ.Ehrhard.Gaussian (coordinateDerivative standardGaussianMeasure)
open scoped Convolution ENNReal NNReal

namespace KPZ.Foundations.FormBound

private theorem contDiff_shiftAverage {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f)
    {v : ℝ≥0} (hv : v ≠ 0) : ContDiff ℝ (⊤ : ℕ∞) (fun x => shiftAverage f x (Real.sqrt v)) := by
  let ρ (z : Fin n → ℝ) := ∏ i, gaussianPDFReal 0 v (z i)
  have hρ : Integrable ρ := Integrable.fintype_prod (fun _ => integrable_gaussianPDFReal 0 v)
  have hρe (z : Fin n → ℝ) : ρ (-z) = ρ z := by simp [ρ, gaussianPDFReal]
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  have heq : (fun x => shiftAverage f x (Real.sqrt v)) = ρ ⋆[L, volume] f := by
    funext x
    have hm : Measurable (fun z => f (x + z)) := hf.continuous.measurable.comp (by fun_prop)
    have h := shiftAverage_density (fun z => f (x + z)) hm 0 hv
    have h' : shiftAverage f x (Real.sqrt v) = ∫ z, ρ z * f (x + z) := by
      simpa only [shiftAverage, zero_add, Pi.zero_apply, ρ] using h
    rw [h']
    calc
      _ = ∫ z, ρ (-z) * f (x + -z) := (integral_neg_eq_self _ volume).symm
      _ = _ := by
        simp_rw [hρe, ← sub_eq_add_neg, MeasureTheory.convolution, L,
          ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  rw [heq]
  exact hs.contDiff_convolution_right L hρ.locallyIntegrable hf

private theorem shift_integrable {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : Measurable f)
    (hi : Integrable f) (c : ℝ) :
    Integrable (fun x => shiftAverage f x c) ∧ (∫ x, shiftAverage f x c) = ∫ x, f x := by
  let μ := standardGaussianMeasure n
  let A (x z : Fin n → ℝ) := f (x + c • z)
  have hm : Measurable (Function.uncurry A) := hf.comp (by fun_prop)
  have hAint : Integrable (Function.uncurry A) (volume.prod μ) := by
    refine (integrable_prod_iff' hm.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · exact ae_of_all _ fun z => (measurePreserving_add_right volume (c • z)).integrable_comp_of_integrable hi
    · have hA (z : Fin n → ℝ) : ∫ x, ‖A x z‖ = ∫ x, ‖f x‖ :=
        integral_add_right_eq_self (fun x => ‖f x‖) (c • z)
      change Integrable (fun z => ∫ x, ‖A x z‖) μ
      simp_rw [hA]
      exact integrable_const _
  refine ⟨hAint.integral_prod_left, ?_⟩
  change (∫ x, ∫ z, A x z ∂μ) = _
  rw [integral_integral_swap hAint]
  have htr (z : Fin n → ℝ) : ∫ x, A x z = ∫ x, f x :=
    integral_add_right_eq_self f (c • z)
  simp_rw [htr]
  simp

/-- The potential-weighted square of a free half step is bounded by the initial square
norm times 1 + t * Λ. -/
public theorem half_step_weighted_sq {n : ℕ} {V : (Fin n → ℝ) → ℝ}
    (hV : Measurable V) {K Λ : ℝ} (hK : ∀ x, |V x| ≤ K) (hΛ : 0 ≤ Λ)
    (hform : ∀ f : (Fin n → ℝ) → ℝ, ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
      (∫ x, V x * f x ^ 2) ≤ Λ * (∫ x, f x ^ 2) +
        (∫ x, ∑ i, (coordinateDerivative f i x) ^ 2) / 2)
    {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f)
    {t : ℝ} (ht : 0 < t) :
    let u := fun x => shiftAverage f x (Real.sqrt (t / 2))
    (∫ x, u x ^ 2) + t * (∫ x, V x * u x ^ 2) ≤ (1 + t * Λ) * ∫ x, f x ^ 2 := by
  let c := Real.sqrt (t / 2)
  let u (x : Fin n → ℝ) := shiftAverage f x c
  have hcsq : c ^ 2 = t / 2 := Real.sq_sqrt (by positivity)
  have hc : c ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  let v : ℝ≥0 := ⟨t / 2, by positivity⟩
  have hv : v ≠ 0 := by
    intro he
    have h := congrArg NNReal.toReal he
    change t / 2 = 0 at h
    linarith
  have hu : ContDiff ℝ (⊤ : ℕ∞) u := contDiff_shiftAverage hf hs (v := v) hv
  have h1 : ContDiff ℝ 1 f := hf.of_le (by simp)
  have hf₂ : Integrable (fun x => f x ^ 2) := by
    refine (hf.continuous.pow 2).integrable_of_hasCompactSupport ?_
    rw [pow_two]
    exact hs.mul_right
  let A (x : Fin n → ℝ) := shiftAverage (fun z => f z ^ 2) x c
  have hA : Integrable A ∧ (∫ x, A x) = ∫ x, f x ^ 2 :=
    shift_integrable (hf.continuous.measurable.pow_const 2) hf₂ c
  have hb (x : Fin n → ℝ) : c ^ 2 * ∑ i, (coordinateDerivative u i x) ^ 2 ≤ A x - u x ^ 2 :=
    shiftAverage_gradient_sq_le h1 hs x c
  have hsq (x : Fin n → ℝ) : u x ^ 2 ≤ A x := by
    have hG : 0 ≤ ∑ i, (coordinateDerivative u i x) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith only [hb x, mul_nonneg (sq_nonneg c) hG]
  have hu₂ : MemLp u 2 volume := by
    refine (memLp_two_iff_integrable_sq hu.continuous.aestronglyMeasurable).2 ?_
    exact hA.1.mono_nonneg (hu.continuous.pow 2).aestronglyMeasurable
      (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ hsq)
  have hd₂ (i : Fin n) : MemLp (coordinateDerivative u i) 2 volume := by
    have hm : Continuous (coordinateDerivative u i) :=
      (hu.continuous_fderiv (by simp)).clm_apply continuous_const
    refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 ?_
    refine (hA.1.const_mul (c ^ 2)⁻¹).mono_nonneg (hm.pow 2).aestronglyMeasurable
      (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ fun x => ?_)
    rw [← div_eq_inv_mul, le_div_iff₀ (sq_pos_of_ne_zero hc), mul_comm]
    have hterm : (coordinateDerivative u i x) ^ 2 ≤ ∑ j, (coordinateDerivative u j x) ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (coordinateDerivative u j x)) (Finset.mem_univ _)
    exact (mul_le_mul_of_nonneg_left hterm (sq_nonneg c)).trans
      ((hb x).trans (sub_le_self _ (sq_nonneg _)))
  have hform_u := form_on_smooth_of_compact
    (μ := volume) (fun i : Fin n => Pi.single i (1 : ℝ)) hV hK hform hu hu₂ hd₂
  have hdiff := integral_shiftAverage_gradient_sq_le h1 hs hc
  change c ^ 2 * (∫ x, ∑ i, (coordinateDerivative u i x) ^ 2) ≤ _ at hdiff
  rw [hcsq] at hdiff
  have hle : (∫ x, u x ^ 2) ≤ ∫ x, f x ^ 2 :=
    (integral_mono hu₂.integrable_sq hA.1 hsq).trans_eq hA.2
  have hpot := mul_le_mul_of_nonneg_left hform_u ht.le
  have hΛ' := mul_le_mul_of_nonneg_left hle (mul_nonneg ht.le hΛ)
  change t * (∫ x, V x * u x ^ 2) ≤ t * (Λ * (∫ x, u x ^ 2) +
    (∫ x, ∑ i, (coordinateDerivative u i x) ^ 2) / 2) at hpot
  change (∫ x, u x ^ 2) + t * (∫ x, V x * u x ^ 2) ≤ (1 + t * Λ) * ∫ x, f x ^ 2
  linarith only [hpot, hdiff, hΛ']

end KPZ.Foundations.FormBound
