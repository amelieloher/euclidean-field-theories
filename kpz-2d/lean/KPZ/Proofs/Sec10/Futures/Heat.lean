module

import KPZ.Proofs.Common.HeatAverages
public import KPZ.Defs.Heights
public import KPZ.Defs.Growth
import KPZ.Proofs.Foundations.Convexity.LaplaceLogConvex
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Lower bounds for the heat averages in the proof of Lemma 10.6. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace KPZ.FuturesProof

open Foundations.HeightHeat

open Foundations.HeightHeat

public theorem smooth_lower {t b : ℝ} (ht : 2 ≤ t) (hb : b = 1 ∨ b = t)
    (h : Height) {C : ℝ} (hC : ∀ x, h x ≤ C) :
    smoothedHeight 1 h 0 - Real.log t ≤ smoothedHeight b h 0 := by
  have ht₀ : 0 < t := by linarith
  rcases hb with rfl | hb
  · have := Real.log_nonneg (show 1 ≤ t by linarith)
    linarith
  subst b
  have hk (x : Plane) : heatKernel 1 x / t ≤ heatKernel t x := by
    unfold heatKernel
    rw [mul_one, mul_div_right_comm, div_eq_mul_inv, ← mul_inv]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    have hh := div_le_div_of_nonneg_left (sq_nonneg ‖x‖) (by norm_num : (0 : ℝ) < 2)
      (show 2 ≤ 2 * t by linarith)
    simpa only [neg_div, mul_one, neg_le_neg_iff] using hh
  have hi := average_integrable one_pos h.continuous.measurable hC 0
  have hpos := average_pos one_pos h.continuous.measurable hC 0
  have he := integral_mono (hi.div_const t)
    (average_integrable ht₀ h.continuous.measurable hC 0) fun x => by
      rw [mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right (hk _) (Real.exp_pos _).le
  rw [integral_div] at he
  have hl := Real.log_le_log (div_pos hpos ht₀) he
  rw [Real.log_div hpos.ne' ht₀.ne'] at hl
  exact hl

public theorem represented_lower (h : Height) {C : ℝ} (hC : ∀ x, h x ≤ C)
    (F : Plane → ℝ) {t : ℝ} (ht : 0 < t)
    (hconv : ConvexOn ℝ univ fun x : Plane =>
      F x + Real.log (heatKernel t (0 - x)) + ‖x‖ ^ 2 / 2)
    (hi : Integrable fun x => heatKernel t (0 - x) *
      Real.exp (smoothedHeight 1 h x + F x)) :
    smoothedHeight 1 h 0 + F 0 - Real.log t - (1 + Real.log 2) ≤
      Real.log (∫ x, heatKernel t (0 - x) * Real.exp (smoothedHeight 1 h x + F x)) := by
  let f (x : Plane) := heatKernel t (0 - x) * Real.exp (smoothedHeight 1 h x + F x)
  let g (x : Plane) := smoothedHeight 1 h x + ‖x‖ ^ 2 / 2 +
    (F x + Real.log (heatKernel t (0 - x)) + ‖x‖ ^ 2 / 2)
  let B := Metric.ball (0 : Plane) 1
  have hg : ConvexOn ℝ univ g := (KPZ.convex_smoothedHeight_add_sq h hC).add hconv
  have hf (x : Plane) : Real.exp (g x - ‖x‖ ^ 2) = f x := by
    rw [show g x - ‖x‖ ^ 2 =
      Real.log (heatKernel t (0 - x)) + (smoothedHeight 1 h x + F x) by dsimp [g]; ring,
      Real.exp_add, Real.exp_log (kernel_pos ht _)]
  have hnon (x : Plane) : 0 ≤ f x := by rw [← hf]; positivity
  have hmid (x : Plane) (hx : x ∈ B) :
      2 * Real.exp (g 0 - 1) ≤ f x + f (-x) := by
    obtain ⟨_, hgc⟩ := hg
    have hc := hgc (x := x) (y := -x) (a := (1 : ℝ) / 2) (b := (1 : ℝ) / 2) (mem_univ _) (mem_univ _)
      (by norm_num) (by norm_num) (by norm_num)
    rw [smul_neg, add_neg_cancel] at hc
    simp only [smul_eq_mul] at hc
    have hn : ‖x‖ < 1 := by simpa [B, Metric.mem_ball, dist_zero_right] using hx
    have hn₂ : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
    have he := Real.exp_le_exp.mpr (show g 0 - 1 ≤
        (1 / 2) * (g x - ‖x‖ ^ 2) + (1 / 2) * (g (-x) - ‖-x‖ ^ 2) by
      rw [norm_neg]; linarith only [hc, hn₂])
    obtain ⟨_, hexp⟩ := convexOn_exp
    have hj := hexp (x := g x - ‖x‖ ^ 2) (y := g (-x) - ‖-x‖ ^ 2)
      (a := (1 : ℝ) / 2) (b := (1 : ℝ) / 2) (mem_univ _) (mem_univ _)
      (by norm_num) (by norm_num) (by norm_num)
    simp only [smul_eq_mul, hf] at hj
    linarith only [he.trans hj]
  have hvol : volume B = ENNReal.ofReal Real.pi := by
    simp [B, EuclideanSpace.volume_ball_fin_two]
  let e : Plane ≃ₗᵢ[ℝ] Plane := LinearIsometryEquiv.neg ℝ
  have heB : e ⁻¹' B = B := by ext x; simp [e, B, Metric.mem_ball, dist_zero_right]
  have hneg : ∫ x in B, f (-x) = ∫ x in B, f x := by
    have he := e.measurePreserving
    have hh := he.setIntegral_preimage_emb e.toMeasurableEquiv.measurableEmbedding f B
    rw [heB] at hh
    exact hh
  have hineg : IntegrableOn (fun x => f (-x)) B := by
    rw [← heB]
    exact (e.measurePreserving.integrableOn_comp_preimage e.toMeasurableEquiv.measurableEmbedding).2
      hi.integrableOn
  have hconst : IntegrableOn (fun _ : Plane => 2 * Real.exp (g 0 - 1)) B :=
    integrableOn_const (by rw [hvol]; exact ENNReal.ofReal_ne_top)
  have hif : IntegrableOn f B := hi.integrableOn
  have hlo := setIntegral_mono_on hconst (hif.add hineg) Metric.isOpen_ball.measurableSet hmid
  change (∫ x in B, _) ≤ ∫ x in B, f x + f (-x) at hlo
  rw [integral_add hif hineg, hneg, setIntegral_const, measureReal_def, hvol,
    ENNReal.toReal_ofReal Real.pi_pos.le, smul_eq_mul] at hlo
  have hwhole : ∫ x in B, f x ≤ ∫ x, f x :=
    integral_mono_measure Measure.restrict_le_self (ae_of_all _ hnon) hi
  have hlow : Real.pi * Real.exp (g 0 - 1) ≤ ∫ x, f x := by linarith only [hlo, hwhole]
  have hl := Real.log_le_log (mul_pos Real.pi_pos (Real.exp_pos _)) hlow
  rw [Real.log_mul Real.pi_ne_zero (Real.exp_ne_zero _), Real.log_exp] at hl
  have hk : Real.log (heatKernel t (0 : Plane)) =
      -(Real.log 2 + Real.log Real.pi + Real.log t) := by
    simp only [heatKernel, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, neg_zero, zero_div, Real.exp_zero, mul_one, Real.log_inv]
    rw [Real.log_mul (by positivity) ht.ne', Real.log_mul (by norm_num) Real.pi_ne_zero]
  dsimp only [g] at hl
  simp only [sub_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    add_zero, sub_zero, hk] at hl
  linarith only [hl]

end KPZ.FuturesProof
