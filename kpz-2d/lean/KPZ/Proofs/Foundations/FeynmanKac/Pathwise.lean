module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The pathwise Duhamel identity

For a bounded measurable `g`, `e^{∫_0^t g} = 1 + ∫_0^t g(s) e^{∫_s^t g} ds`. The function
`s ↦ e^{-∫_0^s g}` is absolutely continuous with derivative `-g e^{-∫_0^s g}` almost everywhere
(Lebesgue differentiation theorem), and the fundamental theorem of calculus for absolutely
continuous functions applies.
-/

open MeasureTheory
open scoped ENNReal

namespace KPZ.Foundations.FeynmanKac

/-- A bounded measurable function is interval integrable. -/
public theorem intervalIntegrable_of_bound {g : ℝ → ℝ} (hg : Measurable g) {K : ℝ}
    (hK : ∀ r, |g r| ≤ K) (a b : ℝ) : IntervalIntegrable g volume a b := by
  rw [intervalIntegrable_iff]
  refine Measure.integrableOn_of_bounded (M := K) (by simp) hg.aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun r => by simpa using hK r

/-- Real pathwise Duhamel identity for a bounded measurable function. -/
public theorem exp_integral_eq {g : ℝ → ℝ} (hg : Measurable g) {K : ℝ} (hK : ∀ r, |g r| ≤ K)
    {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (∫ r in (0 : ℝ)..t, g r) =
      1 + ∫ s in (0 : ℝ)..t, g s * Real.exp (∫ r in s..t, g r) := by
  have hi := intervalIntegrable_of_bound hg hK
  set F : ℝ → ℝ := fun s => ∫ r in (0 : ℝ)..s, g r with hF
  have hFc : Continuous F := intervalIntegral.continuous_primitive hi 0
  have hFac : AbsolutelyContinuousOnInterval F 0 t :=
    (hi 0 t).absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp [ht])
  set φ : ℝ → ℝ := fun s => Real.exp (-F s) with hφ
  have hφac : AbsolutelyContinuousOnInterval φ 0 t := by
    have hc : IsCompact ((fun s => -F s) '' Set.uIcc 0 t) :=
      isCompact_uIcc.image (hFc.neg)
    obtain ⟨L, hL⟩ := (Real.contDiff_exp.locallyLipschitz.locallyLipschitzOn
      (s := (fun s => -F s) '' Set.uIcc 0 t)).exists_lipschitzOnWith_of_compact hc
    exact hL.comp_absolutelyContinuousOnInterval (g := fun s => -F s)
      (fun s hs => Set.mem_image_of_mem _ hs) hFac.neg
  have hderiv : ∀ᵐ s, s ∈ Set.uIcc 0 t → deriv φ s = -(g s * φ s) := by
    filter_upwards [(hi 0 t).ae_hasDerivAt_integral] with s hs hs'
    have h1 : HasDerivAt F (g s) s := hs hs' 0 (by simp [ht])
    have h2 : HasDerivAt φ (-(g s * φ s)) s := by
      convert h1.neg.exp using 1
      simp only [hφ, Pi.neg_apply]
      ring
    exact h2.deriv
  have hftc := hφac.integral_deriv_eq_sub
  have hcongr : ∫ s in (0 : ℝ)..t, deriv φ s = -∫ s in (0 : ℝ)..t, g s * φ s := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hderiv] with s hs hs'
    exact hs (Set.uIoc_subset_uIcc hs')
  have hφt : φ t = Real.exp (-F t) := rfl
  have hφ0 : φ 0 = 1 := by simp [hφ, hF]
  have hmid : ∀ s, (∫ r in s..t, g r) = F t - F s := fun s =>
    (intervalIntegral.integral_interval_sub_left (hi 0 t) (hi 0 s)).symm
  have hEt : (∫ r in (0 : ℝ)..t, g r) = F t := rfl
  have hint : ∫ s in (0 : ℝ)..t, g s * Real.exp (∫ r in s..t, g r) =
      Real.exp (F t) * ∫ s in (0 : ℝ)..t, g s * φ s := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [hmid, hφ, sub_eq_add_neg, Real.exp_add]
    ring
  rw [hint, hEt]
  have : ∫ s in (0 : ℝ)..t, g s * φ s = 1 - Real.exp (-F t) := by
    rw [hcongr, hφt, hφ0] at hftc
    linarith
  rw [this, mul_sub, mul_one, ← Real.exp_add]
  simp

private theorem continuous_tail {g : ℝ → ℝ} (hg : Measurable g) {K : ℝ} (hK : ∀ r, |g r| ≤ K)
    (t : ℝ) : Continuous fun s => ∫ r in s..t, g r := by
  have hi := intervalIntegrable_of_bound hg hK
  have := (intervalIntegral.continuous_primitive hi 0).sub (continuous_const (y := ∫ r in (0 : ℝ)..t, g r))
  refine (this.neg).congr fun s => ?_
  rw [← intervalIntegral.integral_interval_sub_left (hi 0 t) (hi 0 s)]
  simp

/-- The pathwise Duhamel identity in `[0, ∞]`, for a bounded measurable `g ≥ 0`. -/
public theorem ofReal_exp_integral_eq {g : ℝ → ℝ} (hg : Measurable g) {K : ℝ}
    (hg0 : ∀ r, 0 ≤ g r) (hK : ∀ r, g r ≤ K) {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal (Real.exp (∫ r in (0 : ℝ)..t, g r)) =
      1 + ∫⁻ s in Set.Ioo 0 t,
        ENNReal.ofReal (g s) * ENNReal.ofReal (Real.exp (∫ r in s..t, g r)) := by
  have hK' : ∀ r, |g r| ≤ K := fun r => by rw [abs_of_nonneg (hg0 r)]; exact hK r
  have hc := continuous_tail hg hK' t
  set f : ℝ → ℝ := fun s => g s * Real.exp (∫ r in s..t, g r) with hf
  have hfi : IntegrableOn f (Set.Icc 0 t) := by
    have h1 : IntegrableOn g (Set.Icc 0 t) := by
      refine Measure.integrableOn_of_bounded (M := K) (by simp) hg.aestronglyMeasurable ?_
      exact Filter.Eventually.of_forall fun r => by simpa using hK' r
    exact h1.mul_continuousOn ((Real.continuous_exp.comp hc).continuousOn) isCompact_Icc
  have hf0 : ∀ s, 0 ≤ f s := fun s => by
    exact mul_nonneg (hg0 s) (Real.exp_pos _).le
  have key := exp_integral_eq hg hK' ht.le
  have hI : (∫ s in (0 : ℝ)..t, f s) = ∫ s in Set.Ioc 0 t, f s :=
    intervalIntegral.integral_of_le ht.le
  rw [key, hI, ENNReal.ofReal_add zero_le_one (integral_nonneg hf0), ENNReal.ofReal_one]
  congr 1
  rw [ofReal_integral_eq_lintegral_ofReal (hfi.mono_set Set.Ioc_subset_Icc_self)
    (Filter.Eventually.of_forall hf0), setLIntegral_congr Ioo_ae_eq_Ioc]
  refine lintegral_congr fun s => ?_
  rw [ENNReal.ofReal_mul (hg0 s)]

end KPZ.Foundations.FeynmanKac
