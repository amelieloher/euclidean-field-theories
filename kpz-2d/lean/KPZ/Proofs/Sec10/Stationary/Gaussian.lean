module

public import KPZ.Defs.Plane
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import KPZ.Proofs.Sec08.Resolvent.HeatKernel
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import KPZ.Proofs.Common.GaussianKernels
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Semigroup
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization

/-! Gaussian confinement for the perturbed heat averages in Proposition 10.4,
Step 3 of its proof. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.StationaryProof

private theorem heat_inner_mass {t : ℝ} (ht : 0 < t) (y : Plane) :
    (1 / 2 : ℝ) ≤ ∫ x in {x : Plane | ‖y - x‖ ≤ 4 * Real.sqrt t}, heatKernel t (y - x) := by
  let s := {x : Plane | ‖y - x‖ ≤ 4 * Real.sqrt t}
  have hs : MeasurableSet s := measurableSet_le (by fun_prop) measurable_const
  have hu : ∫ x in sᶜ, heatKernel t (y - x) ≤ 1 / 2 := by
    calc
      _ ≤ ∫ x in sᶜ, (1 / 2 : ℝ) * heatKernel (2 * t) (y - x) := by
        apply setIntegral_mono_on (KPZ.Foundations.HeightHeat.kernel_integrable ht y).integrableOn
          ((KPZ.Foundations.HeightHeat.kernel_integrable (by positivity : 0 < 2 * t) y).const_mul
            _).integrableOn hs.compl
        intro x hx
        have hx' : 4 * Real.sqrt t < ‖y - x‖ := lt_of_not_ge hx
        have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ 4 * Real.sqrt t) hx'.le 2
        rw [mul_pow, Real.sq_sqrt ht.le] at hsq
        have he : -‖y - x‖ ^ 2 / (4 * t) ≤ -4 := (div_le_iff₀ (by positivity)).2 (by linarith)
        have hexp : Real.exp (-4) ≤ 1 / 4 := by
          rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
          have hex := Real.add_one_le_exp (4 : ℝ)
          norm_num at hex ⊢
          linarith
        rw [KPZ.heatKernel_double_time ht]
        have := (Real.exp_le_exp.mpr he).trans hexp
        nlinarith only [mul_le_mul_of_nonneg_left this
          (show 0 ≤ 2 * heatKernel (2 * t) (y - x) from by
            exact mul_nonneg (by norm_num) (resolvent_heatKernel_nonneg (by positivity) _))]
      _ ≤ ∫ x, (1 / 2 : ℝ) * heatKernel (2 * t) (y - x) :=
        setIntegral_le_integral
          ((KPZ.Foundations.HeightHeat.kernel_integrable (by positivity : 0 < 2 * t) y).const_mul _)
          (ae_of_all _ fun x => mul_nonneg (by norm_num)
            (resolvent_heatKernel_nonneg (by positivity) _))
      _ = _ := by rw [integral_const_mul, KPZ.Foundations.HeightHeat.kernel_mass (by positivity),
        mul_one]
  have htotal := integral_add_compl hs (KPZ.Foundations.HeightHeat.kernel_integrable ht y)
  rw [KPZ.Foundations.HeightHeat.kernel_mass ht] at htotal
  change _ ≤ ∫ x in s, heatKernel t (y - x)
  linarith only [hu, htotal]

private theorem one_add_rpow_le {w : ℝ} (hw : 1 ≤ w) :
    (1 + w) ^ (9 / 10 : ℝ) ≤ 2 * w ^ (9 / 10 : ℝ) := by
  calc
    _ ≤ (2 * w) ^ (9 / 10 : ℝ) := Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
    _ = 2 ^ (9 / 10 : ℝ) * w ^ (9 / 10 : ℝ) := Real.mul_rpow (by norm_num) (by positivity)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      simpa only [Real.rpow_one] using
        (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
          (show (9 / 10 : ℝ) ≤ 1 by norm_num))

private theorem cutoff_pow {Z : ℝ} (hZ : 1 ≤ Z) {w : ℝ}
    (hw : (128 * Z) ^ (10 / 11 : ℝ) ≤ w) :
    128 * Z ≤ w ^ (11 / 10 : ℝ) := by
  have h0 : 0 ≤ 128 * Z := by positivity
  have h := Real.rpow_le_rpow (Real.rpow_nonneg h0 _) hw (by norm_num : (0 : ℝ) ≤ 11 / 10)
  rwa [← Real.rpow_mul h0, show (10 / 11 : ℝ) * (11 / 10) = 1 by norm_num, Real.rpow_one] at h

private theorem absorb {Z : ℝ} (hZ : 1 ≤ Z) {w : ℝ}
    (hw : (128 * Z) ^ (10 / 11 : ℝ) ≤ w) :
    Z * (1 + w) ^ (9 / 10 : ℝ) + 10 * Z ≤ w ^ 2 / 4 := by
  have h1 : 1 ≤ w :=
    (Real.one_le_rpow (by linarith) (by norm_num : (0 : ℝ) ≤ 10 / 11)).trans hw
  have hwp := cutoff_pow hZ hw
  have hw2 : w ^ (9 / 10 : ℝ) * w ^ (11 / 10 : ℝ) = w ^ 2 := by
    rw [← Real.rpow_add (by positivity), show (9 / 10 : ℝ) + 11 / 10 = 2 by norm_num,
      Real.rpow_two]
  have hm := mul_le_mul_of_nonneg_right hwp (show 0 ≤ w ^ (9 / 10 : ℝ) by positivity)
  have hs := mul_le_mul_of_nonneg_left (one_add_rpow_le h1) (show 0 ≤ Z by linarith)
  have hz := mul_le_mul_of_nonneg_left (Real.one_le_rpow h1 (by norm_num : (0 : ℝ) ≤ 9 / 10))
    (show 0 ≤ Z by linarith)
  nlinarith only [hw2, hm, hs, hz]

/-- The perturbed Gaussian integral is positive, with at least half its mass inside
the cutoff. The squared cutoff also controls the logarithm of the full integral. -/
public theorem perturbed_heat_cutoff {t r A Z : ℝ} (ht : 0 < t) (hr : 0 < r)
    (hA : 1 ≤ A) (hZ : 1 ≤ Z) (hrA : t * A ≤ r ^ 2)
    (y : Plane) (g : Plane → ℝ) (hg : Measurable g)
    (hbound : ∀ x, |g x| ≤ A * Z * (1 + ‖y - x‖ / r) ^ (9 / 10 : ℝ)) :
    let cutoff := (128 * Z) ^ (10 / 11 : ℝ)
    let f := fun x => heatKernel t (y - x) * Real.exp (g x)
    Integrable f ∧
      0 < (∫ x, f x) ∧
      (∫ x, f x) ≤ 2 * ∫ x in {x : Plane | ‖y - x‖ ≤ cutoff * r}, f x ∧
      |Real.log (∫ x, f x)| ≤ 8 * A * cutoff ^ 2 := by
  dsimp only
  let L := (128 * Z) ^ (10 / 11 : ℝ)
  let f := fun x => heatKernel t (y - x) * Real.exp (g x)
  let D := {x : Plane | ‖y - x‖ ≤ L * r}
  change Integrable f ∧ 0 < (∫ x, f x) ∧ (∫ x, f x) ≤ 2 * ∫ x in D, f x
    ∧ |Real.log (∫ x, f x)| ≤ 8 * A * L ^ 2
  have hL : 1 ≤ L := Real.one_le_rpow (by linarith) (by norm_num)
  have hA0 : 0 ≤ A := by linarith
  have hZ0 : 0 ≤ Z := by linarith
  have hAZ : 1 ≤ A * Z := one_le_mul_of_one_le_of_one_le hA hZ
  have hD : MeasurableSet D := measurableSet_le (by fun_prop) measurable_const
  have hf0 : ∀ x, 0 ≤ f x := fun x =>
    mul_nonneg (resolvent_heatKernel_nonneg ht.le _) (Real.exp_pos _).le
  have hquad (x : Plane) : A * (‖y - x‖ / r) ^ 2 ≤ ‖y - x‖ ^ 2 / t := by
    rw [div_pow, ← mul_div_assoc, div_le_div_iff₀ (by positivity) ht]
    nlinarith only [mul_le_mul_of_nonneg_right hrA (sq_nonneg ‖y - x‖)]
  have heq (x : Plane) :
      f x = 2 * heatKernel (2 * t) (y - x) * Real.exp (g x - ‖y - x‖ ^ 2 / (4 * t)) := by
    dsimp only [f]
    rw [KPZ.heatKernel_double_time ht, mul_assoc, ← Real.exp_add, neg_div, add_comm (-(‖y - x‖ ^
      2 / (4 * t))) (g x), ← sub_eq_add_neg]
  have houter (x : Plane) (hx : x ∈ Dᶜ) : g x - ‖y - x‖ ^ 2 / (4 * t) ≤ -(10 * (A * Z)) := by
    have hw : L ≤ ‖y - x‖ / r :=
      (le_div_iff₀ hr).2 (le_of_not_ge (show ¬ ‖y - x‖ ≤ L * r from hx))
    have h := mul_le_mul_of_nonneg_left (absorb hZ hw) hA0
    have hq := hquad x
    have he := (abs_le.mp (hbound x)).2
    rw [show ‖y - x‖ ^ 2 / (4 * t) = (‖y - x‖ ^ 2 / t) / 4 by ring]
    nlinarith only [h, hq, he]
  have hZL : Z ≤ L ^ 2 := by
    have h := cutoff_pow hZ (le_refl L)
    have h' := Real.rpow_le_rpow_of_exponent_le hL
      (by norm_num : (11 / 10 : ℝ) ≤ 2)
    rw [Real.rpow_two] at h'
    linarith only [h, h', hZ]
  have hLsq : 1 ≤ L ^ 2 := one_le_pow₀ hL
  have hinner (x : Plane) (hx : x ∈ D) :
      g x - ‖y - x‖ ^ 2 / (4 * t) ≤ A * L ^ 2 := by
    have hx' : ‖y - x‖ / r ≤ L := (div_le_iff₀ hr).2 hx
    have he := (abs_le.mp (hbound x)).2
    have hmono := Real.rpow_le_rpow (show 0 ≤ 1 + ‖y - x‖ / r by positivity)
      (add_le_add_right hx' 1) (by norm_num : (0 : ℝ) ≤ 9 / 10)
    have hpow : Z * (1 + L) ^ (9 / 10 : ℝ) ≤ L ^ 2 := by
      have hh := absorb hZ (le_refl L)
      linarith
    have h := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left hmono hZ0).trans hpow) hA0
    have hq : 0 ≤ ‖y - x‖ ^ 2 / (4 * t) := by positivity
    nlinarith only [he, h, hq]
  have hmajor (x : Plane) : f x ≤ (2 * Real.exp (A * L ^ 2)) * heatKernel (2 * t) (y - x) := by
    have hx : g x - ‖y - x‖ ^ 2 / (4 * t) ≤ A * L ^ 2 := by
      by_cases hx : x ∈ D
      · exact hinner x hx
      · exact (houter x hx).trans ((neg_nonpos.mpr (by positivity)).trans (by positivity))
    rw [heq, mul_right_comm 2]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hx) (by norm_num))
      (resolvent_heatKernel_nonneg (by positivity) _)
  have hheat := KPZ.Foundations.HeightHeat.kernel_integrable (show 0 < 2 * t by positivity) y
  have hf : Integrable f := by
    have hfm : Measurable f := (KPZ.measurable_heatKernel_sub_left t y).mul hg.exp
    apply Integrable.mono' (hheat.const_mul (2 * Real.exp (A * L ^ 2))) hfm.aestronglyMeasurable
    exact ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hf0 x)]
      exact hmajor x
  have hup : ∫ x, f x ≤ 2 * Real.exp (A * L ^ 2) := calc
    _ ≤ ∫ x, (2 * Real.exp (A * L ^ 2)) * heatKernel (2 * t) (y - x) :=
      integral_mono hf (hheat.const_mul _) hmajor
    _ = _ := by rw [integral_const_mul, KPZ.Foundations.HeightHeat.kernel_mass (by positivity),
      mul_one]
  let S := {x : Plane | ‖y - x‖ ≤ 4 * Real.sqrt t}
  have hS : MeasurableSet S := measurableSet_le (by fun_prop) measurable_const
  have hrS : Real.sqrt t ≤ r := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) hr.le).1
    rw [Real.sq_sqrt ht.le]
    exact (le_mul_of_one_le_right ht.le hA).trans hrA
  have hlo : (1 / 2) * Real.exp (-(5 * (A * Z))) ≤ ∫ x, f x := calc
    _ ≤ Real.exp (-(5 * (A * Z))) * ∫ x in S, heatKernel t (y - x) := by
      rw [mul_comm (1 / 2 : ℝ)]
      exact mul_le_mul_of_nonneg_left (heat_inner_mass ht y) (Real.exp_pos _).le
    _ = ∫ x in S, Real.exp (-(5 * (A * Z))) * heatKernel t (y - x) := by
      rw [integral_const_mul]
    _ ≤ ∫ x in S, f x := by
      apply setIntegral_mono_on ((KPZ.Foundations.HeightHeat.kernel_integrable ht y).const_mul
        _).integrableOn hf.integrableOn hS
      intro x hx
      have hw : ‖y - x‖ / r ≤ 4 := (div_le_iff₀ hr).2
        (le_trans hx (mul_le_mul_of_nonneg_left hrS (by norm_num)))
      have hp : (1 + ‖y - x‖ / r) ^ (9 / 10 : ℝ) ≤ 5 := calc
        _ ≤ (5 : ℝ) ^ (9 / 10 : ℝ) := Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
        _ ≤ _ := by
          simpa only [Real.rpow_one] using
            (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 5)
              (show (9 / 10 : ℝ) ≤ 1 by norm_num))
      have he := (abs_le.mp (hbound x)).1
      have hglo : -(5 * (A * Z)) ≤ g x := by
        linarith only [he, mul_le_mul_of_nonneg_left hp (mul_nonneg hA0 hZ0)]
      rw [mul_comm, show f x = _ from rfl]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hglo) (resolvent_heatKernel_nonneg ht.le _)
    _ ≤ _ := setIntegral_le_integral hf (ae_of_all _ hf0)
  have hpos : 0 < ∫ x, f x := lt_of_lt_of_le (by positivity) hlo
  have htail : ∫ x in Dᶜ, f x ≤ 2 * Real.exp (-(10 * (A * Z))) := calc
    _ ≤ ∫ x in Dᶜ, (2 * Real.exp (-(10 * (A * Z)))) * heatKernel (2 * t) (y - x) := by
      apply setIntegral_mono_on hf.integrableOn (hheat.const_mul _).integrableOn hD.compl
      intro x hx
      rw [heq, mul_right_comm 2]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (houter x hx)) (by norm_num))
        (resolvent_heatKernel_nonneg (by positivity) _)
    _ ≤ ∫ x, (2 * Real.exp (-(10 * (A * Z)))) * heatKernel (2 * t) (y - x) :=
      setIntegral_le_integral (hheat.const_mul _) (ae_of_all _ fun x =>
        mul_nonneg (by positivity) (resolvent_heatKernel_nonneg (by positivity) _))
    _ = _ := by rw [integral_const_mul, KPZ.Foundations.HeightHeat.kernel_mass (by positivity),
      mul_one]
  have hexp : 8 ≤ Real.exp (5 * (A * Z)) := by
    have he := Real.add_one_le_exp (5 / 2 : ℝ)
    have he' : Real.exp (5 / 2) * Real.exp (5 / 2) = Real.exp 5 := by
      rw [← Real.exp_add]
      norm_num
    have h8 : 8 ≤ Real.exp 5 := by nlinarith only [he, he', sq_nonneg (Real.exp (5 / 2) - 7 / 2)]
    exact h8.trans (Real.exp_le_exp.mpr (by linarith))
  have hsmall : 2 * Real.exp (-(10 * (A * Z))) ≤ (1 / 4) * Real.exp (-(5 * (A * Z))) := by
    have he' : Real.exp (-(5 * (A * Z))) ≤ 1 / 8 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      norm_num
      exact hexp
    rw [show -(10 * (A * Z)) = -(5 * (A * Z)) + -(5 * (A * Z)) by ring, Real.exp_add]
    nlinarith only [mul_le_mul_of_nonneg_left he' (Real.exp_pos (-(5 * (A * Z)))).le]
  have hsplit := integral_add_compl hD hf
  have hloglo := Real.log_le_log (by positivity) hlo
  have hlogup := Real.log_le_log hpos hup
  have hlogtwo : Real.log 2 ≤ 1 := by
    simpa only [show (2 : ℝ) - 1 = 1 by norm_num] using
      Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at hloglo hlogup
  rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.log_inv] at hloglo
  refine ⟨hf, hpos, by linarith only [hlo, htail, hsmall, hsplit], abs_le.2 ⟨?_, ?_⟩⟩
  · have hsize := mul_le_mul_of_nonneg_left hZL hA0
    have hsize' := one_le_mul_of_one_le_of_one_le hA hLsq
    nlinarith only [hlogtwo, hloglo, hsize, hsize']
  · have hsize := one_le_mul_of_one_le_of_one_le hA hLsq
    nlinarith only [hlogtwo, hlogup, hsize]

private theorem log_ratio_of_pointwise {f₁ f₂ : Plane → ℝ} {D : Set Plane}
    (hD : MeasurableSet D) (hf₁ : Integrable f₁) (hf₂ : Integrable f₂)
    (hf₁' : 0 < ∫ x, f₁ x) (hf₂' : 0 < ∫ x, f₂ x)
    (h₂ : ∀ x, 0 ≤ f₂ x) (hhalf : (∫ x, f₁ x) ≤ 2 * ∫ x in D, f₁ x)
    {B : ℝ} (hcompare : ∀ x ∈ D, f₁ x ≤ Real.exp B * f₂ x) :
    Real.log (∫ x, f₁ x) - Real.log (∫ x, f₂ x) ≤ B + Real.log 2 := by
  have hpart : ∫ x in D, f₁ x ≤ Real.exp B * ∫ x, f₂ x := calc
    _ ≤ ∫ x in D, Real.exp B * f₂ x :=
      setIntegral_mono_on hf₁.integrableOn (hf₂.const_mul _).integrableOn hD hcompare
    _ = _ * ∫ x in D, f₂ x := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (setIntegral_le_integral hf₂ (ae_of_all _ h₂))
      (Real.exp_pos _).le
  have hfull : ∫ x, f₁ x ≤ (2 * Real.exp B) * ∫ x, f₂ x := by
    rw [mul_assoc]
    linarith only [hhalf, hpart]
  have hlog := Real.log_le_log hf₁' hfull
  rw [Real.log_mul (by positivity) hf₂'.ne',
    Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at hlog
  linarith only [hlog]

/-- Comparison of the logarithms on a common truncation disk, with the
Gaussian shift cost separated from the difference of the perturbations. -/
public theorem perturbed_heat_compare {t r A Z c B : ℝ} (ht : 0 < t) (hr : 0 < r)
    (hA : 1 ≤ A) (hZ : 1 ≤ Z) (hrA : r ^ 2 = t * A) (hc : 1 ≤ c)
    (y : Plane) (hy : ‖y‖ ≤ c * r) (g₀ g₁ : Plane → ℝ)
    (hg₀ : Measurable g₀) (hg₁ : Measurable g₁)
    (h₀ : ∀ x, |g₀ x| ≤ A * Z * (1 + ‖x‖ / r) ^ (9 / 10 : ℝ))
    (h₁ : ∀ x, |g₁ x| ≤ A * Z * (1 + ‖y - x‖ / r) ^ (9 / 10 : ℝ))
    (hB : ∀ x : Plane, ‖x‖ ≤ (c + (128 * Z) ^ (10 / 11 : ℝ)) * r → |g₁ x - g₀ x| ≤ B) :
    |Real.log (∫ x, heatKernel t (y - x) * Real.exp (g₁ x)) -
      Real.log (∫ x, heatKernel t (0 - x) * Real.exp (g₀ x))| ≤
      c * (3 * c + 2 * (128 * Z) ^ (10 / 11 : ℝ)) * A / 2 + B + Real.log 2 := by
  let L := (128 * Z) ^ (10 / 11 : ℝ)
  let f₀ := fun x => heatKernel t (0 - x) * Real.exp (g₀ x)
  let f₁ := fun x => heatKernel t (y - x) * Real.exp (g₁ x)
  let D := {x : Plane | ‖x‖ ≤ (c + L) * r}
  let D₀ := {x : Plane | ‖(0 : Plane) - x‖ ≤ L * r}
  let D₁ := {x : Plane | ‖y - x‖ ≤ L * r}
  have hD : MeasurableSet D := measurableSet_le (by fun_prop) measurable_const
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hc0 : 0 ≤ c := by linarith
  have hD₀D : D₀ ⊆ D := fun x hx => by
    change ‖(0 : Plane) - x‖ ≤ L * r at hx
    rw [zero_sub, norm_neg] at hx
    exact hx.trans (mul_le_mul_of_nonneg_right (by linarith) hr.le)
  have hD₁D : D₁ ⊆ D := fun x hx => by
    change ‖y - x‖ ≤ L * r at hx
    change ‖x‖ ≤ (c + L) * r
    have h := norm_add_le y (x - y)
    rw [add_sub_cancel, norm_sub_rev x] at h
    linarith only [h, hy, hx, add_mul c L r]
  obtain ⟨hf₀, hp₀, hh₀, _⟩ :=
    perturbed_heat_cutoff ht hr hA hZ hrA.ge 0 g₀ hg₀ (by simpa only [zero_sub, norm_neg])
  obtain ⟨hf₁, hp₁, hh₁, _⟩ := perturbed_heat_cutoff ht hr hA hZ hrA.ge y g₁ hg₁ h₁
  have hf₀nonneg (x : Plane) : 0 ≤ f₀ x :=
    mul_nonneg (resolvent_heatKernel_nonneg ht.le _) (Real.exp_pos _).le
  have hf₁nonneg (x : Plane) : 0 ≤ f₁ x :=
    mul_nonneg (resolvent_heatKernel_nonneg ht.le _) (Real.exp_pos _).le
  have hhalf₀ : (∫ x, f₀ x) ≤ 2 * ∫ x in D, f₀ x := hh₀.trans
    (mul_le_mul_of_nonneg_left (setIntegral_mono_set hf₀.integrableOn
      (ae_of_all _ hf₀nonneg) hD₀D.eventuallyLE) (by norm_num))
  have hhalf₁ : (∫ x, f₁ x) ≤ 2 * ∫ x in D, f₁ x := hh₁.trans
    (mul_le_mul_of_nonneg_left (setIntegral_mono_set hf₁.integrableOn
      (ae_of_all _ hf₁nonneg) hD₁D.eventuallyLE) (by norm_num))
  let M := c * (3 * c + 2 * L) * A / 2
  have hshift (x : Plane) (hx : x ∈ D) :
      |(-‖y - x‖ ^ 2 / (2 * t)) - (-‖x‖ ^ 2 / (2 * t))| ≤ M := by
    have hx' : ‖x‖ ≤ (c + L) * r := hx
    have habs : |‖y - x‖ - ‖x‖| ≤ ‖y‖ := by
      simpa only [norm_neg, sub_neg_eq_add, sub_add_cancel] using
        (abs_norm_sub_norm_le (y - x) (-x))
    have hadd : ‖y - x‖ + ‖x‖ ≤ (3 * c + 2 * L) * r := by
      have h := norm_sub_le y x
      linarith only [h, hy, hx', add_mul c L r, add_mul (3 * c) (2 * L) r]
    rw [show (-‖y - x‖ ^ 2 / (2 * t)) - (-‖x‖ ^ 2 / (2 * t)) =
      -(‖y - x‖ - ‖x‖) * (‖y - x‖ + ‖x‖) / (2 * t) by ring]
    rw [abs_div, abs_mul, abs_neg, abs_of_nonneg (show 0 ≤ 2 * t by positivity),
      abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    apply (div_le_iff₀ (by positivity)).2
    calc
      _ ≤ (c * r) * ((3 * c + 2 * L) * r) :=
        mul_le_mul (habs.trans hy) hadd (by positivity) (by positivity)
      _ = M * (2 * t) := by
        dsimp only [M]
        calc
          _ = c * (3 * c + 2 * L) * r ^ 2 := by ring
          _ = _ := by rw [hrA]; ring
  have he (x : Plane) (hx : x ∈ D) :
      |(-‖y - x‖ ^ 2 / (2 * t) + g₁ x) - (-‖x‖ ^ 2 / (2 * t) + g₀ x)| ≤ M + B := by
    rw [add_sub_add_comm]
    exact (abs_add_le ..).trans (add_le_add (hshift x hx) (hB x hx))
  have hf₀form (x : Plane) :
      f₀ x = (2 * Real.pi * t)⁻¹ * Real.exp (-‖x‖ ^ 2 / (2 * t) + g₀ x) := by
    simp only [f₀, heatKernel, zero_sub, norm_neg, mul_assoc, ← Real.exp_add]
  have hf₁form (x : Plane) :
      f₁ x = (2 * Real.pi * t)⁻¹ * Real.exp (-‖y - x‖ ^ 2 / (2 * t) + g₁ x) := by
    simp only [f₁, heatKernel, mul_assoc, ← Real.exp_add]
  have hup (x : Plane) (hx : x ∈ D) : f₁ x ≤ Real.exp (M + B) * f₀ x := by
    rw [hf₀form, hf₁form, mul_left_comm, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by positivity)
    linarith only [(abs_le.mp (he x hx)).2]
  have hlo (x : Plane) (hx : x ∈ D) : f₀ x ≤ Real.exp (M + B) * f₁ x := by
    rw [hf₀form, hf₁form, mul_left_comm, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by positivity)
    linarith only [(abs_le.mp (he x hx)).1]
  exact abs_sub_le_iff.2 ⟨log_ratio_of_pointwise hD hf₁ hf₀ hp₁ hp₀ hf₀nonneg hhalf₁ hup,
    log_ratio_of_pointwise hD hf₀ hf₁ hp₀ hp₁ hf₁nonneg hhalf₀ hlo⟩

end KPZ.StationaryProof
