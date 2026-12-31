module

public import Phi44Eps.Defs.S1112.CutoffFixedPoint
import Phi44Eps.Proofs.S1112.Free.Heat

/-!
# Translations of the Gaussian factor

Paper `paper/phi44eps.tex`, lines 4430–4435. The proof of Lemma 12.3 uses that a translation by `a` changes `𝒫_t * Q_t` by at most `C|a|/t` in total variation. This holds because it holds for the factor `Q_t`. For the
heat kernel the bound follows from `h(x)h(x+a) = e^{-|a|²/(8u)} h(x + a/2)²` and the inequality of the means, without a gradient.
-/

public section

open MeasureTheory
open scoped ENNReal RealInnerProductSpace

namespace Phi44Eps.Proofs.ClosePoints

open FreeField

private theorem abs_sub_mean (A B l : ℝ) (hl : 0 < l) : |A ^ 2 - B ^ 2| ≤ l / 2 * (A ^ 2 + B ^ 2 - 2 * (A * B)) + 1 / (2 * l) * (A ^ 2 + B ^ 2 + 2 * (A * B)) := by
  have h (s : ℝ) (hs : s ^ 2 = 1) : s * (A ^ 2 - B ^ 2) ≤ l / 2 * (A ^ 2 + B ^ 2 - 2 * (A * B)) + 1 / (2 * l) * (A ^ 2 + B ^ 2 + 2 * (A * B)) := by
    have h1 : l / 2 * (A ^ 2 + B ^ 2 - 2 * (A * B)) + 1 / (2 * l) * (A ^ 2 + B ^ 2 + 2 * (A * B)) - s * (A ^ 2 - B ^ 2) =
        1 / (2 * l) * (l * (A - B) - s * (A + B)) ^ 2 + 1 / (2 * l) * (1 - s ^ 2) * (A + B) ^ 2 := by
      field_simp
      ring
    have h2 : 0 ≤ 1 / (2 * l) * (l * (A - B) - s * (A + B)) ^ 2 := by positivity
    rw [hs, sub_self, mul_zero, zero_mul, add_zero] at h1
    linarith
  exact abs_le'.2 ⟨by simpa using h 1 (by norm_num), by simpa using h (-1) (by norm_num)⟩

private theorem heat_mul {u : ℝ} (hu : 0 < u) (x a : Space) :
    Real.sqrt (heat u (x + a)) * Real.sqrt (heat u x) = Real.exp (-(‖a‖ ^ 2 / (16 * u))) * heat u (x + (2⁻¹ : ℝ) • a) := by
  have hc : 0 ≤ (4 * Real.pi * u) ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg (by have := Real.pi_pos; positivity) _
  have hn : ‖x + a‖ ^ 2 + ‖x‖ ^ 2 = 2 * ‖x + (2⁻¹ : ℝ) • a‖ ^ 2 + ‖a‖ ^ 2 / 2 := by
    rw [norm_add_sq_real, norm_add_sq_real, inner_smul_right, norm_smul]
    norm_num
    ring
  rw [← Real.sqrt_mul (heat_nonneg hu.le _), Real.sqrt_eq_iff_mul_self_eq (mul_nonneg (heat_nonneg hu.le _) (heat_nonneg hu.le _)) (mul_nonneg (Real.exp_pos _).le (heat_nonneg hu.le _))]
  simp only [heat]
  have e : Real.exp (-(‖x + a‖ ^ 2 / (4 * u))) * Real.exp (-(‖x‖ ^ 2 / (4 * u))) =
      (Real.exp (-(‖a‖ ^ 2 / (16 * u))) * Real.exp (-(‖x + (2⁻¹ : ℝ) • a‖ ^ 2 / (4 * u)))) * (Real.exp (-(‖a‖ ^ 2 / (16 * u))) * Real.exp (-(‖x + (2⁻¹ : ℝ) • a‖ ^ 2 / (4 * u)))) := by
    simp only [← Real.exp_add]
    congr 1
    have h : ‖x + a‖ ^ 2 = 2 * ‖x + (2⁻¹ : ℝ) • a‖ ^ 2 + ‖a‖ ^ 2 / 2 - ‖x‖ ^ 2 := by linarith
    rw [h]
    field_simp
    ring
  linear_combination (((4 * Real.pi * u) ^ (-(3 / 2 : ℝ))) ^ 2) * e

private theorem integral_combination {f g h : Space → ℝ} (hf : Integrable f) (hg : Integrable g) (hh : Integrable h) {c d : ℝ} :
    ∫ x, (c * (f x + g x - h x) + d * (f x + g x + h x)) = c * ((∫ x, f x) + (∫ x, g x) - ∫ x, h x) + d * ((∫ x, f x) + (∫ x, g x) + ∫ x, h x) := by
  have i1 : Integrable fun x => f x + g x := hf.add hg
  have i2 : Integrable fun x => f x + g x - h x := i1.sub hh
  have i3 : Integrable fun x => f x + g x + h x := i1.add hh
  rw [integral_add (i2.const_mul c) (i3.const_mul d), integral_const_mul, integral_const_mul, integral_sub i1 hh, integral_add i1 hh, integral_add hf hg]

/-- A translation by `a` changes the heat kernel at the time `u` by at most `|a|/√u` in `L¹`. -/
private theorem integral_heat_translate_le {u : ℝ} (hu : 0 < u) (a : Space) : ∫ x, |heat u (x + a) - heat u x| ≤ ‖a‖ / Real.sqrt u := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  have hs : 0 < Real.sqrt u := Real.sqrt_pos.2 hu
  have hn : 0 < ‖a‖ := norm_pos_iff.2 ha
  set b : ℝ := ‖a‖ / (4 * Real.sqrt u) with hb
  have hb0 : 0 < b := by positivity
  have hb2 : b ^ 2 = ‖a‖ ^ 2 / (16 * u) := by rw [hb, div_pow, mul_pow, Real.sq_sqrt hu.le]; norm_num
  set e : ℝ := Real.exp (-(‖a‖ ^ 2 / (16 * u))) with he
  have he1 : e ≤ 1 := Real.exp_le_one_iff.2 (by rw [← hb2]; nlinarith)
  have he2 : 1 - e ≤ b ^ 2 := by
    have := Real.add_one_le_exp (-(‖a‖ ^ 2 / (16 * u)))
    rw [hb2]
    linarith
  have i0 := integrable_heat hu
  have i1 := i0.comp_add_right a
  have i2 := (i0.comp_add_right ((2⁻¹ : ℝ) • a)).const_mul (2 * e)
  have e0 := integral_heat_one hu
  have e1 : ∫ x, heat u (x + a) = 1 := by rw [integral_add_right_eq_self (heat u) a, e0]
  have e2 : ∫ x, 2 * e * heat u (x + (2⁻¹ : ℝ) • a) = 2 * e := by rw [integral_const_mul, integral_add_right_eq_self (heat u) ((2⁻¹ : ℝ) • a), e0, mul_one]
  have hp (x : Space) : |heat u (x + a) - heat u x| ≤ b⁻¹ / 2 * (heat u (x + a) + heat u x - 2 * e * heat u (x + (2⁻¹ : ℝ) • a)) +
      1 / (2 * b⁻¹) * (heat u (x + a) + heat u x + 2 * e * heat u (x + (2⁻¹ : ℝ) • a)) := by
    have h := abs_sub_mean (Real.sqrt (heat u (x + a))) (Real.sqrt (heat u x)) b⁻¹ (by positivity)
    rw [Real.sq_sqrt (heat_nonneg hu.le _), Real.sq_sqrt (heat_nonneg hu.le _), heat_mul hu] at h
    simpa only [mul_assoc] using h
  refine (integral_mono (i1.sub i0).abs ((((i1.add i0).sub i2).const_mul _).add (((i1.add i0).add i2).const_mul _)) hp).trans ?_
  have h1 : ∫ x, (b⁻¹ / 2 * (heat u (x + a) + heat u x - 2 * e * heat u (x + (2⁻¹ : ℝ) • a)) + 1 / (2 * b⁻¹) * (heat u (x + a) + heat u x + 2 * e * heat u (x + (2⁻¹ : ℝ) • a))) =
      b⁻¹ / 2 * (1 + 1 - 2 * e) + 1 / (2 * b⁻¹) * (1 + 1 + 2 * e) := by
    rw [integral_combination i1 i0 i2, e0, e1, e2]
  refine h1.le.trans ?_
  have h2 : b⁻¹ / 2 * (1 + 1 - 2 * e) ≤ b := by
    calc b⁻¹ / 2 * (1 + 1 - 2 * e) = b⁻¹ * (1 - e) := by ring
      _ ≤ b⁻¹ * b ^ 2 := by gcongr
      _ = b := by field_simp
  have h3 : 1 / (2 * b⁻¹) * (1 + 1 + 2 * e) ≤ 2 * b := by
    calc 1 / (2 * b⁻¹) * (1 + 1 + 2 * e) = b * (1 + e) := by field_simp; ring
      _ ≤ 2 * b := by nlinarith
  have h4 : 4 * b = ‖a‖ / Real.sqrt u := by rw [hb]; field_simp
  linarith

private theorem density_eq (ε t : ℝ) (x : Space) : cutDensity ε t x = alphaExp ε * cutMass ε t * heat (t ^ 2) x := rfl

section Cut

variable {ε t : ℝ} (ht : 0 < t) (hp : 0 ≤ alphaExp ε * cutMass ε t)

include ht hp

private theorem density_nonneg (x : Space) : 0 ≤ cutDensity ε t x := mul_nonneg hp (heat_nonneg (by positivity) x)

omit hp in
private theorem integrable_density : Integrable (cutDensity ε t) := (integrable_heat (pow_pos ht 2)).const_mul _

theorem integral_cutDensityMeasure (f : Space → ℝ) : ∫ x, f x ∂cutDensityMeasure ε t = ∫ x, cutDensity ε t x * f x := by
  rw [cutDensityMeasure, integral_withDensity_eq_integral_toReal_smul₀ (integrable_density ht).1.aemeasurable.ennreal_ofReal (.of_forall fun x => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (density_nonneg ht hp _), smul_eq_mul]

omit hp in
theorem finite_cutDensityMeasure : IsFiniteMeasure (cutDensityMeasure ε t) := by
  unfold cutDensityMeasure
  exact isFiniteMeasure_withDensity_ofReal (integrable_density ht).2

theorem cutDensityMeasure_univ : (cutDensityMeasure ε t).real Set.univ = alphaExp ε * cutMass ε t := by
  have h := integral_cutDensityMeasure ht hp fun _ => 1
  simp only [integral_const, smul_eq_mul, mul_one, density_eq] at h
  rw [h, integral_const_mul, integral_heat_one (pow_pos ht 2), mul_one]

theorem measureFourier_cutDensityMeasure (q : Space) : measureFourier (cutDensityMeasure ε t) q = cutDensityFourier ε t q := by
  rw [measureFourier, integral_cutDensityMeasure ht hp]
  simp only [density_eq, mul_assoc (alphaExp ε * cutMass ε t)]
  rw [integral_const_mul, integral_heat_cos (pow_pos ht 2), cutDensityFourier]

omit ht hp in
theorem isEven_cutDensityMeasure (ε t : ℝ) : IsEvenMeasure (cutDensityMeasure ε t) := by
  have hm : Measurable fun x : Space => ENNReal.ofReal (cutDensity ε t x) := by unfold cutDensity spaceHeatKernel; fun_prop
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hf' : Measurable fun x => f (-x) := hf.comp measurable_neg
  rw [lintegral_map hf measurable_neg, cutDensityMeasure, lintegral_withDensity_eq_lintegral_mul _ hm hf, lintegral_withDensity_eq_lintegral_mul _ hm hf',
    ← lintegral_neg_eq_self]
  simp [cutDensity, spaceHeatKernel]

/-- The change of the integral of a test function against `Q_t` under a translation. -/
theorem cutDensityMeasure_translate_le (a : Space) {f : Space → ℝ} (hf : Measurable f) (h1 : ∀ x, |f x| ≤ 1) :
    |∫ x, (f (x + a) - f x) ∂cutDensityMeasure ε t| ≤ alphaExp ε * cutMass ε t * (‖a‖ / t) := by
  have hi := integrable_density (ε := ε) ht
  have hb {g : Space → ℝ} (hg : Integrable g) : Integrable fun x => g x * f x := hg.mul_bdd (c := 1) hf.aestronglyMeasurable (.of_forall h1)
  have i1 : Integrable fun x => cutDensity ε t x * f (x + a) := hi.mul_bdd (c := 1) (hf.comp (measurable_add_const a)).aestronglyMeasurable (.of_forall fun x => h1 _)
  have i2 : Integrable fun x => cutDensity ε t (x + -a) := hi.comp_add_right (-a)
  have e1 : ∫ x, cutDensity ε t x * f (x + a) = ∫ x, cutDensity ε t (x + -a) * f x := by
    rw [← integral_add_right_eq_self (μ := (volume : Measure Space)) (fun x => cutDensity ε t (x + -a) * f x) a]
    simp only [add_neg_cancel_right]
  have e2 : ∫ x, (f (x + a) - f x) ∂cutDensityMeasure ε t = ∫ x, (cutDensity ε t (x + -a) - cutDensity ε t x) * f x := by
    rw [integral_cutDensityMeasure ht hp]
    simp only [mul_sub, sub_mul]
    rw [integral_sub i1 (hb hi), e1, integral_sub (hb i2) (hb hi)]
  rw [e2]
  have h2 : ∫ x, |cutDensity ε t (x + -a) - cutDensity ε t x| ≤ alphaExp ε * cutMass ε t * (‖a‖ / t) := by
    simp only [density_eq, ← mul_sub, abs_mul (alphaExp ε * cutMass ε t), abs_of_nonneg hp]
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ((integral_heat_translate_le (pow_pos ht 2) (-a)).trans_eq ?_) hp
    rw [norm_neg, Real.sqrt_sq ht.le]
  refine (abs_integral_le_integral_abs).trans ((integral_mono (hb (i2.sub hi)).abs (i2.sub hi).abs fun x => ?_).trans h2)
  simp only [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (h1 x)

end Cut

end Phi44Eps.Proofs.ClosePoints
