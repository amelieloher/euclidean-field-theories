module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Order.Interval.Set.Union

/-!
# Gaussian integrals along a moving coordinate

The one-dimensional periodic Gaussian bound used in Step 5 of the proof of Lemma 8.4.
The period parameter is zero in the planar case.
-/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ

@[expose] public noncomputable def moments_lineGaussian (a x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(x ^ 2) / (8 * a)))

/-- The Gaussian factor in one coordinate, periodised at positive side length. -/
@[expose] public noncomputable def moments_linePeriodized (a L x : ℝ) : ℝ≥0∞ :=
  if L = 0 then moments_lineGaussian a x else
    ∑' k : ℤ, moments_lineGaussian a (x + (k : ℝ) * L)

private theorem moments_lineGaussian_measurable (a : ℝ) : Measurable (moments_lineGaussian a) := by
  unfold moments_lineGaussian
  fun_prop

public theorem moments_linePeriodized_measurable (a L : ℝ) :
    Measurable (moments_linePeriodized a L) := by
  change Measurable (fun x => if L = 0 then moments_lineGaussian a x else
    ∑' k : ℤ, moments_lineGaussian a (x + (k : ℝ) * L))
  by_cases h : L = 0
  · simp only [h, ↓reduceIte]
    exact moments_lineGaussian_measurable a
  · simp only [ite_eq_right h]
    exact Measurable.tsum fun k => (moments_lineGaussian_measurable a).comp
      (measurable_id.add_const ((k : ℝ) * L))

public theorem moments_linePeriodized_neg (a L x : ℝ) :
    moments_linePeriodized a L (-x) = moments_linePeriodized a L x := by
  have he (z : ℝ) : moments_lineGaussian a (-z) = moments_lineGaussian a z := by
    rw [moments_lineGaussian, moments_lineGaussian, neg_sq]
  by_cases h : L = 0
  · simpa only [moments_linePeriodized, h, ↓reduceIte] using he x
  · simp only [moments_linePeriodized, ite_eq_right h]
    rw [← (Equiv.neg ℤ).tsum_eq (fun k => moments_lineGaussian a (x + (k : ℝ) * L))]
    apply tsum_congr
    intro k
    rw [Equiv.neg_apply, Int.cast_neg]
    rw [← he (x + -(k : ℝ) * L)]
    congr 1
    ring

private theorem moments_lineGaussian_integral (a : ℝ) (ha : 0 < a) :
    (∫⁻ x, moments_lineGaussian a x) = ENNReal.ofReal (Real.sqrt (Real.pi * (8 * a))) := by
  have h (x : ℝ) : -(x ^ 2) / (8 * a) = -((8 * a)⁻¹) * x ^ 2 := by ring
  simp_rw [moments_lineGaussian, h]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_mul_sq (by positivity))
    (ae_of_all _ (fun x => (Real.exp_pos _).le)), integral_gaussian, div_inv_eq_mul]

private theorem moments_linePeriodized_one_period (a : ℝ) (ha : 0 < a)
    {L : ℝ} (hL : 0 < L) (A : ℝ) :
    (∫⁻ x in Ioc A (A + L), moments_linePeriodized a L x) =
      ENNReal.ofReal (Real.sqrt (Real.pi * (8 * a))) := by
  let G := AddSubgroup.zmultiples L
  let e : ℤ ≃ G := Equiv.ofInjective (fun n : ℤ => n • L) (zsmul_left_strictMono hL).injective
  let _ : Countable G := e.surjective.countable
  let : VAddInvariantMeasure G ℝ volume :=
    ⟨fun c s _ => measure_preimage_add _ _ _⟩
  have hm (k : ℤ) : Measurable (fun x => moments_lineGaussian a (x + (k : ℝ) * L)) :=
    (moments_lineGaussian_measurable a).comp (measurable_id.add_const _)
  simp_rw [moments_linePeriodized, ite_eq_right hL.ne', lintegral_tsum (fun k => (hm k).aemeasurable),
    ← moments_lineGaussian_integral a ha]
  rw [(isAddFundamentalDomain_Ioc hL A volume).lintegral_eq_tsum'']
  rw [← e.tsum_eq (fun g : G => ∫⁻ x in Ioc A (A + L), moments_lineGaussian a (g +ᵥ x))]
  apply tsum_congr
  intro k
  apply lintegral_congr
  intro x
  congr 1
  change x + (k : ℝ) * L = k • L + x
  rw [zsmul_eq_mul, add_comm]

public theorem moments_linePeriodized_interval (a : ℝ) (ha : 0 < a)
    {L : ℝ} (hL : 0 ≤ L) {A B : ℝ} (hAB : A ≤ B) :
    (∫⁻ x in Ioc A B, moments_linePeriodized a L x) ≤
      ENNReal.ofReal (Real.sqrt (Real.pi * (8 * a)) * (1 + (B - A) / L)) := by
  by_cases hL₀ : L = 0
  · subst L
    simp only [moments_linePeriodized, ↓reduceIte, div_zero, add_zero, mul_one]
    rw [← moments_lineGaussian_integral a ha]
    exact lintegral_mono' Measure.restrict_le_self le_rfl
  have hL' := lt_of_le_of_ne hL (Ne.symm hL₀)
  let N := ⌈(B - A) / L⌉₊
  let b (i : ℕ) := A + i * L
  have hB : B ≤ b N := by
    have := (div_le_iff₀ hL').mp (Nat.le_ceil ((B - A) / L))
    dsimp only [b]
    linarith
  have hN : (N : ℝ) ≤ 1 + (B - A) / L := by
    have := Nat.ceil_lt_add_one (div_nonneg (sub_nonneg.mpr hAB) hL)
    linarith
  have hperiods (j : ℕ) :
      (∫⁻ x in Ioc A (b j), moments_linePeriodized a L x) ≤
        (j : ℝ≥0∞) * ENNReal.ofReal (Real.sqrt (Real.pi * (8 * a))) := by
    induction j with
    | zero => simp [b]
    | succ j ih =>
      have h₁ : A ≤ b j := le_add_of_nonneg_right (by positivity)
      have hb : b (j + 1) = b j + L := by simp only [b, Nat.cast_add, Nat.cast_one]; ring
      rw [hb, ← Ioc_union_Ioc_eq_Ioc h₁ (by linarith)]
      exact (lintegral_union_le _ _ _).trans (by
        rw [moments_linePeriodized_one_period a ha hL', Nat.cast_succ, add_mul, one_mul]
        exact add_le_add_left ih _)
  have he : (N : ℝ≥0∞) * ENNReal.ofReal (Real.sqrt (Real.pi * (8 * a))) =
      ENNReal.ofReal (Real.sqrt (Real.pi * (8 * a)) * (N : ℝ)) := by
    rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _), ENNReal.ofReal_natCast, mul_comm]
  exact ((lintegral_mono_set (Ioc_subset_Ioc_right hB)).trans (hperiods N)).trans
    (he.trans_le (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hN (Real.sqrt_nonneg _))))

private theorem moments_lintegral_line_affine (F : ℝ → ℝ≥0∞) (x : ℝ)
    {b : ℝ} (hb : 0 < b) (A B : ℝ) :
    (∫⁻ s in Ioo A B, F (x + b * s)) =
      ENNReal.ofReal b⁻¹ * ∫⁻ y in Ioo (x + b * A) (x + b * B), F y := by
  let e₀ := (Homeomorph.smul (isUnit_iff_ne_zero.2 hb.ne').unit : ℝ ≃ₜ ℝ).toMeasurableEquiv
  let ea := (Homeomorph.addLeft x).toMeasurableEquiv
  let e := e₀.trans ea
  have he (s : ℝ) : e s = x + b * s := rfl
  have hmap : Measure.map e (volume : Measure ℝ) = ENNReal.ofReal b⁻¹ • volume := by
    change Measure.map (ea ∘ e₀) volume = _
    rw [← Measure.map_map ea.measurable e₀.measurable]
    have h₀ : Measure.map e₀ (volume : Measure ℝ) = ENNReal.ofReal b⁻¹ • volume := by
      change Measure.map (fun x : ℝ => b • x) volume = _
      rw [Measure.map_addHaar_smul volume hb.ne', Module.finrank_self, pow_one,
        abs_of_nonneg (inv_nonneg.mpr hb.le)]
    rw [h₀, Measure.map_smul _ ea.measurable.aemeasurable]
    exact congrArg (fun μ : Measure ℝ => ENNReal.ofReal b⁻¹ • μ)
      (measurePreserving_add_left volume x).map_eq
  have hpre : e ⁻¹' Ioo (x + b * A) (x + b * B) = Ioo A B := by
    ext s
    simp only [mem_preimage, mem_Ioo, he, add_lt_add_iff_left, mul_lt_mul_iff_right₀ hb]
  have hmap' : Measure.map e (volume.restrict (Ioo A B)) =
      ENNReal.ofReal b⁻¹ • volume.restrict (Ioo (x + b * A) (x + b * B)) := by
    rw [← hpre, ← e.measurableEmbedding.restrict_map, hmap, Measure.restrict_smul]
  change _ = ENNReal.ofReal b⁻¹ • (∫⁻ y in Ioo (x + b * A) (x + b * B), F y)
  rw [← lintegral_smul_measure, ← hmap', e.measurableEmbedding.lintegral_map]
  rfl

public theorem moments_linePeriodized_drift (a : ℝ) (ha : 0 < a) {L : ℝ} (hL : 0 ≤ L)
    (x : ℝ) {b : ℝ} (hb : b ≠ 0) :
    (∫⁻ s in Ioo a (2 * a), moments_linePeriodized a L (x + b * s)) ≤
      ENNReal.ofReal (|b|⁻¹ * Real.sqrt (Real.pi * (8 * a)) * (1 + a * |b| / L)) := by
  have h (x c : ℝ) (hc : 0 < c) :
      (∫⁻ s in Ioo a (2 * a), moments_linePeriodized a L (x + c * s)) ≤
        ENNReal.ofReal (c⁻¹ * Real.sqrt (Real.pi * (8 * a)) * (1 + a * c / L)) := by
    rw [moments_lintegral_line_affine _ x hc, mul_assoc,
      ENNReal.ofReal_mul (inv_nonneg.mpr hc.le)]
    apply mul_le_mul' le_rfl
    refine (lintegral_mono_set Ioo_subset_Ioc_self).trans ?_
    have hAB : x + c * a ≤ x + c * (2 * a) := by gcongr; linarith
    have hh := moments_linePeriodized_interval a ha hL hAB
    rwa [show x + c * (2 * a) - (x + c * a) = a * c by ring] at hh
  rcases hb.lt_or_gt with hb' | hb'
  · rw [abs_of_neg hb']
    convert h (-x) (-b) (neg_pos.mpr hb') using 2
    funext s
    rw [show -x + -b * s = -(x + b * s) by ring, moments_linePeriodized_neg]
  · simpa only [abs_of_pos hb'] using h x b hb'

end KPZ

