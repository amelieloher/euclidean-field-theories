module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# The weighted Schur form bound

Used in Step 2 of the proof of Lemma 8.4.
-/

open MeasureTheory
open scoped ENNReal

namespace KPZ

private theorem resolventSchur_cancel {p q : ℝ≥0∞}
    (hp : p ≠ 0) (hpt : p ≠ ⊤) (hq : q ≠ 0) (hqt : q ≠ ⊤) :
    (q * p⁻¹) * (p * q⁻¹) = 1 := by
  calc
    _ = (p * p⁻¹) * (q * q⁻¹) := by ac_rfl
    _ = 1 := by rw [ENNReal.mul_inv_cancel hp hpt, ENNReal.mul_inv_cancel hq hqt, mul_one]

private theorem resolventSchur_half_two (a : ℝ≥0∞) :
    (a ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = a := by
  rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]

private theorem resolventSchur_sq_half (a : ℝ≥0∞) :
    (a ^ (2 : ℕ)) ^ (1 / 2 : ℝ) = a := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

public theorem resolventSchur_form {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
    {K : X × Y → ℝ≥0∞} {p g : X → ℝ≥0∞} {q h : Y → ℝ≥0∞}
    {A B : ℝ≥0∞}
    (hK : Measurable K) (hp : Measurable p) (hq : Measurable q)
    (hg : Measurable g) (hh : Measurable h)
    (hp₀ : ∀ x, p x ≠ 0) (hp₁ : ∀ x, p x ≠ ⊤)
    (hq₀ : ∀ y, q y ≠ 0) (hq₁ : ∀ y, q y ≠ ⊤)
    (hrow : ∀ᵐ x ∂μ, (∫⁻ y, K (x, y) * q y ∂ν) ≤ A * p x)
    (hcol : ∀ᵐ y ∂ν, (∫⁻ x, K (x, y) * p x ∂μ) ≤ B * q y) :
    (∫⁻ x, ∫⁻ y, g x * K (x, y) * h y ∂ν ∂μ) ≤
      (A * B) ^ (1 / 2 : ℝ) *
        (∫⁻ x, g x ^ (2 : ℕ) ∂μ) ^ (1 / 2 : ℝ) *
        (∫⁻ y, h y ^ (2 : ℕ) ∂ν) ^ (1 / 2 : ℝ) := by
  let F : X × Y → ℝ≥0∞ := fun z => g z.1 ^ (2 : ℕ) * K z * (q z.2 * (p z.1)⁻¹)
  let G : X × Y → ℝ≥0∞ := fun z => h z.2 ^ (2 : ℕ) * K z * (p z.1 * (q z.2)⁻¹)
  have hF : Measurable F :=
    ((hg.comp measurable_fst).pow_const _ |>.mul hK).mul
      ((hq.comp measurable_snd).mul (hp.comp measurable_fst).inv)
  have hG : Measurable G :=
    ((hh.comp measurable_snd).pow_const _ |>.mul hK).mul
      ((hp.comp measurable_fst).mul (hq.comp measurable_snd).inv)
  have hFint : (∫⁻ z, F z ∂μ.prod ν) ≤ A * ∫⁻ x, g x ^ (2 : ℕ) ∂μ := by
    rw [lintegral_prod _ hF.aemeasurable, ← lintegral_const_mul A (hg.pow_const _)]
    apply lintegral_mono_ae
    filter_upwards [hrow] with x hx
    dsimp only [F]
    calc
      _ = g x ^ (2 : ℕ) * (p x)⁻¹ * ∫⁻ y, K (x, y) * q y ∂ν := by
        have hm : Measurable (fun y => K (x, y) * q y) :=
          (hK.comp (measurable_const.prodMk measurable_id)).mul hq
        rw [← lintegral_const_mul _ hm]
        exact lintegral_congr fun y => by ac_rfl
      _ ≤ g x ^ (2 : ℕ) * (p x)⁻¹ * (A * p x) := by gcongr
      _ = A * g x ^ (2 : ℕ) := by
        calc
          _ = A * g x ^ (2 : ℕ) * (p x * (p x)⁻¹) := by ac_rfl
          _ = _ := by rw [ENNReal.mul_inv_cancel (hp₀ x) (hp₁ x), mul_one]
  have hGint : (∫⁻ z, G z ∂μ.prod ν) ≤ B * ∫⁻ y, h y ^ (2 : ℕ) ∂ν := by
    rw [lintegral_prod_symm _ hG.aemeasurable, ← lintegral_const_mul B (hh.pow_const _)]
    apply lintegral_mono_ae
    filter_upwards [hcol] with y hy
    dsimp only [G]
    calc
      _ = h y ^ (2 : ℕ) * (q y)⁻¹ * ∫⁻ x, K (x, y) * p x ∂μ := by
        have hm : Measurable (fun x => K (x, y) * p x) :=
          (hK.comp (measurable_id.prodMk measurable_const)).mul hp
        rw [← lintegral_const_mul _ hm]
        exact lintegral_congr fun x => by ac_rfl
      _ ≤ h y ^ (2 : ℕ) * (q y)⁻¹ * (B * q y) := by gcongr
      _ = B * h y ^ (2 : ℕ) := by
        calc
          _ = B * h y ^ (2 : ℕ) * (q y * (q y)⁻¹) := by ac_rfl
          _ = _ := by rw [ENNReal.mul_inv_cancel (hq₀ y) (hq₁ y), mul_one]
  have hprod (z : X × Y) :
      F z ^ (1 / 2 : ℝ) * G z ^ (1 / 2 : ℝ) = g z.1 * K z * h z.2 := by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    have heq : F z * G z =
        (g z.1 * K z * h z.2) ^ (2 : ℕ) * ((q z.2 * (p z.1)⁻¹) * (p z.1 * (q z.2)⁻¹)) := by
      dsimp only [F, G]
      simp only [pow_two]
      ac_rfl
    rw [heq, resolventSchur_cancel (hp₀ z.1) (hp₁ z.1) (hq₀ z.2) (hq₁ z.2),
      mul_one, resolventSchur_sq_half]
  have hH : (2 : ℝ).HolderConjugate 2 := by norm_num [Real.holderConjugate_iff]
  calc
    _ = ∫⁻ z, F z ^ (1 / 2 : ℝ) * G z ^ (1 / 2 : ℝ) ∂μ.prod ν := by
      have hm : Measurable (fun z => F z ^ (1 / 2 : ℝ) * G z ^ (1 / 2 : ℝ)) :=
        (hF.pow_const _).mul (hG.pow_const _)
      rw [lintegral_prod _ hm.aemeasurable]
      simp_rw [hprod]
    _ ≤ (∫⁻ z, F z ∂μ.prod ν) ^ (1 / 2 : ℝ) *
        (∫⁻ z, G z ∂μ.prod ν) ^ (1 / 2 : ℝ) := by
      simpa only [Pi.mul_apply, resolventSchur_half_two] using
        ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.prod ν) hH
          (hF.pow_const (1 / 2 : ℝ)).aemeasurable (hG.pow_const (1 / 2 : ℝ)).aemeasurable
    _ ≤ (A * ∫⁻ x, g x ^ (2 : ℕ) ∂μ) ^ (1 / 2 : ℝ) *
        (B * ∫⁻ y, h y ^ (2 : ℕ) ∂ν) ^ (1 / 2 : ℝ) := by
      gcongr
    _ = _ := by
      simp only [ENNReal.mul_rpow_of_nonneg _ _ (show (0 : ℝ) ≤ 1 / 2 by norm_num)]
      ac_rfl

end KPZ
