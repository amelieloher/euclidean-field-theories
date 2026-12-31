module

public import Phi44.Statements.S1011.PoissonSlices
public import Phi44.Proofs.S1011.Cov.SliceResidual
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The representation of the Poisson slice as a bounded resolvent
around a real value of the dispersion (paper lines 3186–3192). -/

namespace Phi44.Proofs

open Filter MeasureTheory Complex Set
open scoped ENNReal

private noncomputable def den (r y : ℝ) : ℝ := (1 - r) ^ 2 + r * y

private theorem abs_mul_le_den {σ : Prop} {r a y : ℝ}
    (hr' : σ → 0 ≤ r)
    (hy : a ≤ y) (hy' : ¬σ → a ≤ 4 - y) :
    |r| * a ≤ den r y := by
  by_cases h : 0 ≤ r
  · rw [abs_of_nonneg h]
    exact (mul_le_mul_of_nonneg_left hy h).trans (le_add_of_nonneg_left (sq_nonneg _))
  · have hnot : ¬σ := fun hs => h (hr' hs)
    rw [abs_of_neg (lt_of_not_ge h)]
    unfold den
    have hh := mul_le_mul_of_nonneg_left (hy' hnot) (neg_nonneg.mpr (le_of_not_ge h))
    have he : (1 - r) ^ 2 + r * y = (1 + r) ^ 2 + (-r) * (4 - y) := by ring
    rw [he]
    exact hh.trans (le_add_of_nonneg_left (sq_nonneg _))

private theorem den_pos {σ : Prop} {r a y : ℝ}
    (hr' : σ → 0 ≤ r)
    (ha : 0 < a) (hy : a ≤ y) (hy' : ¬σ → a ≤ 4 - y) : 0 < den r y := by
  by_cases h : r = 0
  · norm_num [h, den]
  exact (mul_pos (abs_pos.mpr h) ha).trans_le (abs_mul_le_den hr' hy hy')

private theorem kernel_bound {σ : Prop} {r y a : ℝ}
    (hr : r ∈ Ioo (-1 : ℝ) 1) (hr' : σ → 0 ≤ r)
    (ha : 0 < a) (hy : a ≤ y) (hy' : ¬σ → a ≤ 4 - y) :
    0 ≤ (1 - r ^ 2) / den r y ∧ (1 - r ^ 2) / den r y ≤ max 4 (2 / a) := by
  have hd := den_pos hr' ha hy hy'
  have hrs : r ^ 2 ≤ 1 := by
    have hh := pow_le_pow_left₀ (abs_nonneg r) (abs_le.mpr ⟨hr.1.le, hr.2.le⟩) 2
    simpa only [sq_abs, one_pow] using hh
  refine ⟨div_nonneg (sub_nonneg.mpr hrs) hd.le, ?_⟩
  by_cases h : |r| ≤ 1 / 2
  · have hl : (1 / 4 : ℝ) ≤ den r y := by
      by_cases hh : 0 ≤ r
      · unfold den
        have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (show 1 / 2 ≤ 1 - r by linarith only [(abs_le.mp h).2]) 2
        linarith only [hsq, mul_nonneg hh (ha.le.trans hy)]
      · have hy'₀ := hy' (fun hs => hh (hr' hs))
        rw [den, show (1 - r) ^ 2 + r * y = (1 + r) ^ 2 + (-r) * (4 - y) by ring]
        have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (show 1 / 2 ≤ 1 + r by linarith only [(abs_le.mp h).1]) 2
        linarith only [hsq, mul_nonneg (neg_nonneg.mpr (le_of_not_ge hh)) (ha.le.trans hy'₀)]
    calc
      _ ≤ 1 / (1 / 4 : ℝ) := (div_le_div_of_nonneg_right (by linarith only [sq_nonneg r]) hd.le).trans
        (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hl)
      _ = 4 := by norm_num
      _ ≤ _ := le_max_left _ _
  · have hl : a / 2 ≤ den r y := by
      have hh := mul_le_mul_of_nonneg_right (le_of_lt (lt_of_not_ge h)) ha.le
      exact (by linarith only [hh, abs_mul_le_den hr' hy hy'] : a / 2 ≤ den r y)
    calc
      _ ≤ 1 / (a / 2) := (div_le_div_of_nonneg_right (by linarith only [sq_nonneg r]) hd.le).trans
        (div_le_div_of_nonneg_left (by norm_num) (half_pos ha) hl)
      _ = 2 / a := by field_simp [ha.ne']
      _ ≤ _ := le_max_right _ _

/-- After multiplying the measure by the Poisson kernel at a reference
dispersion, the slice on a rescaled disc is the resolvent of a uniformly
bounded real function. -/
public theorem covariance_poisson_resolvent
    (Θ : Measure ℝ) [IsFiniteMeasure Θ] {onRight : Prop}
    (hΘ : Θ (Ioo (-1 : ℝ) 1)ᶜ = 0) (hΘr : onRight → Θ (Iio 0) = 0)
    {y ρ : ℝ} (hρ : 0 < ρ) (hy : 20 * ρ ≤ y) (hy' : ¬onRight → 20 * ρ ≤ 4 - y) :
    ∃ (μ : Measure ℝ) (h : ℝ → ℝ), IsFiniteMeasure μ ∧ Measurable h ∧ (∀ r, |h r| ≤ 1 / 20) ∧
      ∀ z : ℝ, |z| ≤ 2 →
        Integrable (fun r => (1 - r ^ 2) / ((1 - r) ^ 2 + r * (y + ρ * z))) Θ ∧
        covariance_sliceResolvent μ h (z : ℂ) =
          ((∫ r, (1 - r ^ 2) / ((1 - r) ^ 2 + r * (y + ρ * z)) ∂Θ : ℝ) : ℂ) := by
  classical
  let S := Ioo (-1 : ℝ) 1 ∩ (if onRight then Ici 0 else univ)
  have hSm : MeasurableSet S := by
    apply measurableSet_Ioo.inter
    split_ifs
    · exact measurableSet_Ici
    · exact MeasurableSet.univ
  have hSr {r : ℝ} (hr : r ∈ S) : r ∈ Ioo (-1 : ℝ) 1 ∧ (onRight → 0 ≤ r) := by
    refine ⟨hr.1, fun h => ?_⟩
    exact (by simpa only [h, ite_true] using hr.2 : r ∈ Ici 0)
  have hS : ∀ᵐ r ∂Θ, r ∈ S := by
    have h₀ : ∀ᵐ r ∂Θ, r ∈ Ioo (-1 : ℝ) 1 := ae_iff.mpr hΘ
    by_cases hr : onRight
    · have h₁ : ∀ᵐ r ∂Θ, 0 ≤ r := ae_iff.mpr (by
        have hset : {a : ℝ | ¬0 ≤ a} = Iio 0 := by ext a; exact not_le
        rw [hset]
        exact hΘr hr)
      filter_upwards [h₀, h₁] with r h0 h1
      exact ⟨h0, by simpa only [hr, ite_true] using (show r ∈ Ici 0 from h1)⟩
    · exact h₀.mono fun r h0 => ⟨h0, by simp only [hr, ite_false, mem_univ]⟩
  let f (r : ℝ) := (1 - r ^ 2) / den r y
  let h (r : ℝ) := if r ∈ S then ρ * r / den r y else 0
  let μ := Θ.withDensity (fun r => ENNReal.ofReal (f r))
  have hfM : Measurable f := by unfold f den; fun_prop
  have hMa : Measurable h := Measurable.ite hSm (by unfold den; fun_prop) measurable_const
  have ha : 0 < 20 * ρ := by positivity
  have hfb (r : ℝ) (hr : r ∈ S) := kernel_bound (hSr hr).1 (hSr hr).2 ha hy hy'
  have hfI : Integrable f Θ := by
    apply Integrable.of_bound hfM.aestronglyMeasurable (max 4 (2 / (20 * ρ)))
    filter_upwards [hS] with r hr
    rw [Real.norm_eq_abs, abs_of_nonneg (hfb r hr).1]
    exact (hfb r hr).2
  let : IsFiniteMeasure μ := isFiniteMeasure_withDensity_ofReal hfI.hasFiniteIntegral
  have hh (r : ℝ) : |h r| ≤ 1 / 20 := by
    by_cases hr : r ∈ S
    · simp only [h, ite_eq_left hr, abs_div, abs_of_pos (den_pos (hSr hr).2 ha hy hy'),
        abs_mul, abs_of_pos hρ]
      apply (div_le_iff₀ (den_pos (hSr hr).2 ha hy hy')).mpr
      have hl := abs_mul_le_den (hSr hr).2 hy hy'
      have hle : 20 * (ρ * |r|) ≤ den r y := by
        convert hl using 1
        ring
      linarith only [hle]
    · norm_num [h, hr]
  refine ⟨μ, h, inferInstance, hMa, hh, ?_⟩
  intro z hz
  have hzl := abs_le.mp hz
  have hk (r : ℝ) (hr : r ∈ S) :
      0 ≤ 1 + z * h r ∧ (1 - r ^ 2) / den r (y + ρ * z) = f r * (1 + z * h r)⁻¹ := by
    have hden := den_pos (hSr hr).2 ha hy hy'
    have hh' := mul_le_mul hz (hh r) (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
    rw [← abs_mul] at hh'
    have hpos : 0 < 1 + z * h r := by linarith only [(abs_le.mp hh').1]
    refine ⟨hpos.le, ?_⟩
    have hd : den r (y + ρ * z) = den r y * (1 + z * h r) := by
      simp only [h, ite_eq_left hr]
      change (1 - r) ^ 2 + r * (y + ρ * z) = ((1 - r) ^ 2 + r * y) *
        (1 + z * (ρ * r / ((1 - r) ^ 2 + r * y)))
      have hh' : (1 - r) ^ 2 + r * y ≠ 0 := hden.ne'
      field_simp [hh']
      ring
    rw [hd]
    change (1 - r ^ 2) / (den r y * (1 + z * h r)) =
      (1 - r ^ 2) / den r y * (1 + z * h r)⁻¹
    rw [div_mul_eq_div_mul_one_div, one_div]
  have hya : 18 * ρ ≤ y + ρ * z := by
    have hl := mul_le_mul_of_nonneg_left hzl.1 hρ.le
    linarith only [hl, hy]
  have hya' (hn : ¬onRight) : 18 * ρ ≤ 4 - (y + ρ * z) := by
    have hl := mul_le_mul_of_nonneg_left hzl.2 hρ.le
    linarith only [hl, hy' hn]
  have hfit : Integrable (fun r => (1 - r ^ 2) / den r (y + ρ * z)) Θ := by
    have hm : Measurable (fun r : ℝ => (1 - r ^ 2) / den r (y + ρ * z)) := by
      unfold den
      fun_prop
    apply Integrable.of_bound hm.aestronglyMeasurable (max 4 (2 / (18 * ρ)))
    filter_upwards [hS] with r hr
    have hh := kernel_bound (hSr hr).1 (hSr hr).2 (by positivity : 0 < 18 * ρ) hya hya'
    rw [Real.norm_eq_abs, abs_of_nonneg hh.1]
    exact hh.2
  refine ⟨hfit, ?_⟩
  unfold covariance_sliceResolvent
  simp only [← ofReal_mul, ← ofReal_add, ← ofReal_one, ← ofReal_inv]
  change (∫ w, (((1 + z * h w)⁻¹ : ℝ) : ℂ) ∂μ) = _
  have he : (∫ w, (((1 + z * h w)⁻¹ : ℝ) : ℂ) ∂μ) =
      ((∫ w, (1 + z * h w)⁻¹ ∂μ : ℝ) : ℂ) := integral_ofReal
  rw [he]
  apply congrArg ofReal
  change (∫ r, (1 + z * h r)⁻¹ ∂Θ.withDensity (fun r => ENNReal.ofReal (f r))) =
    ∫ r, (1 - r ^ 2) / den r (y + ρ * z) ∂Θ
  rw [integral_withDensity_eq_integral_toReal_smul₀ hfM.aemeasurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [hS] with r hr
  rw [ENNReal.toReal_ofReal (hfb r hr).1, smul_eq_mul, (hk r hr).2]

end Phi44.Proofs
