module

public import KPZ.Defs.Growth
import KPZ.Proofs.Sec10.Stationary.Gaussian
import KPZ.Proofs.Sec08.Resolvent.HeatKernel
import KPZ.Proofs.Common.GaussianKernels

/-! A deterministic tail for the conditional density in
Step 2 of the proof of Proposition 10.5, using the Gaussian integral bound from the
stationary-height argument. -/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.LocalisationProof

private theorem normalized_exponent {w A Z L g B : ℝ}
    (hA : 1 ≤ A) (hZ : 1 ≤ Z) (hL : 2048 * Z ≤ L) (hw : L ≤ w)
    (hg : g ≤ A * Z * (1 + w) ^ (9 / 10 : ℝ)) (hB : -8 * A * (128 * Z) ^ 2 ≤ B) :
    g - A * w ^ 2 / 4 - B ≤ -(L ^ 2 / 8) := by
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  have hZ₀ : 0 ≤ Z := zero_le_one.trans hZ
  have hw₁ : 1 ≤ w := by linarith
  have hw₀ : 0 ≤ w := zero_le_one.trans hw₁
  have hL₀ : 0 ≤ L := by linarith
  have hpow : (1 + w) ^ (9 / 10 : ℝ) ≤ 1 + w := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (show 1 ≤ 1 + w by linarith) (by norm_num : (9 / 10 : ℝ) ≤ 1)
  have he₁ : Z * (1 + w) ≤ w ^ 2 / 32 := by
    have h₁ := mul_le_mul_of_nonneg_right (show 64 * Z ≤ w by linarith) hw₀
    have h₂ := mul_le_mul_of_nonneg_left (show 1 ≤ w from hw₁) hZ₀
    nlinarith only [h₁, h₂]
  have he₂ : 8 * (128 * Z) ^ 2 ≤ w ^ 2 / 32 := by
    have h := pow_le_pow_left₀ (show 0 ≤ 2048 * Z by positivity) (hL.trans hw) 2
    nlinarith only [h]
  have he₃ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hZ₀) hA₀
  have he₄ := mul_le_mul_of_nonneg_left he₁ hA₀
  have he₅ := mul_le_mul_of_nonneg_left he₂ hA₀
  have he₆ := mul_le_mul_of_nonneg_right hA (sq_nonneg w)
  have he₇ := pow_le_pow_left₀ hL₀ hw 2
  nlinarith only [he₃, he₄, he₅, he₆, he₇, hg, hB]

/-- At sufficiently large radius the normalized perturbed heat measure has
Gaussian tails. A linear cutoff in the perturbation suffices for the use
with arbitrary polynomial moments. -/
public theorem perturbed_heat_tail {t r A Z L : ℝ} (ht : 0 < t) (hr : 0 < r)
    (hA : 1 ≤ A) (hZ : 1 ≤ Z) (hrA : t * A ≤ r ^ 2) (hL : 2048 * Z ≤ L)
    (y : Plane) (g : Plane → ℝ) (hg : Measurable g)
    (hbound : ∀ x, |g x| ≤ A * Z * (1 + ‖y - x‖ / r) ^ (9 / 10 : ℝ)) :
    let f := fun x => ENNReal.ofReal (heatKernel t (y - x) * Real.exp (g x))
    let D := ∫⁻ x, f x
    (D⁻¹ • volume.withDensity f) {x | L * r < ‖y - x‖} ≤
      ENNReal.ofReal (2 * Real.exp (-(L ^ 2 / 8))) := by
  intro f D
  obtain ⟨hint, hpos, _, hlog⟩ :=
    KPZ.StationaryProof.perturbed_heat_cutoff ht hr hA hZ hrA y g hg hbound
  let B := Real.log (∫ x, heatKernel t (y - x) * Real.exp (g x))
  have hB : -8 * A * (128 * Z) ^ 2 ≤ B := by
    have hpow : (128 * Z) ^ (10 / 11 : ℝ) ≤ 128 * Z := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (show 1 ≤ 128 * Z by linarith) (by norm_num : (10 / 11 : ℝ) ≤ 1)
    have hsq := pow_le_pow_left₀ (Real.rpow_nonneg (by positivity) _) hpow 2
    have h := mul_le_mul_of_nonneg_left hsq (show 0 ≤ 8 * A by positivity)
    dsimp only at hlog
    change |B| ≤ 8 * A * ((128 * Z) ^ (10 / 11 : ℝ)) ^ 2 at hlog
    linarith only [h, (abs_le.mp hlog).1]
  have hnon (x : Plane) : 0 ≤ heatKernel t (y - x) * Real.exp (g x) :=
    mul_nonneg (resolvent_heatKernel_nonneg ht.le _) (Real.exp_pos _).le
  have hD : D = ENNReal.ofReal (Real.exp B) := by
    dsimp only [D, f, B]
    rw [Real.exp_log hpos, ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnon)]
  let E : Set Plane := {x | L * r < ‖y - x‖}
  have hE : MeasurableSet E := measurableSet_lt measurable_const (by fun_prop)
  change (D⁻¹ • volume.withDensity f) E ≤ _
  rw [Measure.smul_apply, withDensity_apply _ hE, hD]
  change (ENNReal.ofReal (Real.exp B))⁻¹ * (∫⁻ x in E, f x) ≤ _
  have hf : Measurable f := by
    dsimp only [f]
    refine ((?hm : Measurable (fun x : Plane => heatKernel t (y - x))).mul hg.exp).ennreal_ofReal
    unfold heatKernel
    fun_prop
  rw [← lintegral_const_mul _ hf]
  have hpt (x : Plane) (hx : x ∈ E) :
      (ENNReal.ofReal (Real.exp B))⁻¹ * f x ≤
        ENNReal.ofReal (2 * Real.exp (-(L ^ 2 / 8))) * ENNReal.ofReal (heatKernel (2 * t) (y - x)) := by
    let w := ‖y - x‖ / r
    have hw : L ≤ w := (le_div_iff₀ hr).2 hx.le
    have hquad : A * w ^ 2 ≤ ‖y - x‖ ^ 2 / t := by
      dsimp only [w]
      rw [div_pow, ← mul_div_assoc, div_le_div_iff₀ (by positivity) ht]
      nlinarith only [mul_le_mul_of_nonneg_right hrA (sq_nonneg ‖y - x‖)]
    have he := normalized_exponent hA hZ hL hw ((le_abs_self _).trans (hbound x)) hB
    have hfinal : g x - ‖y - x‖ ^ 2 / (4 * t) - B ≤ -(L ^ 2 / 8) := by
      rw [show ‖y - x‖ ^ 2 / (4 * t) = (‖y - x‖ ^ 2 / t) / 4 by ring]
      linarith only [he, hquad]
    rw [← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [KPZ.heatKernel_double_time ht]
    calc
      _ = (2 * heatKernel (2 * t) (y - x)) * Real.exp (g x - ‖y - x‖ ^ 2 / (4 * t) - B) := by
        simp only [Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg, neg_mul]
        ring
      _ ≤ (2 * heatKernel (2 * t) (y - x)) * Real.exp (-(L ^ 2 / 8)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hfinal)
          (mul_nonneg (by norm_num) (resolvent_heatKernel_nonneg (by positivity) _))
      _ = _ := by ring
  have hh : Measurable (fun x : Plane => ENNReal.ofReal (heatKernel (2 * t) (y - x))) := by
    unfold heatKernel
    fun_prop
  calc
    _ ≤ ∫⁻ x in E, ENNReal.ofReal (2 * Real.exp (-(L ^ 2 / 8))) *
        ENNReal.ofReal (heatKernel (2 * t) (y - x)) := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem hE] with x hx
      exact hpt x hx
    _ ≤ _ := by
      rw [lintegral_const_mul _ hh]
      exact (mul_le_mul_of_nonneg_left
        ((lintegral_mono' Measure.restrict_le_self le_rfl).trans_eq
          (KPZ.lintegral_heatKernel_sub_left (by positivity) y))
        zero_le).trans_eq (mul_one _)

end KPZ.LocalisationProof
