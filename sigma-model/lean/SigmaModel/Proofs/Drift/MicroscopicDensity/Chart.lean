module

public import SigmaModel.Proofs.Drift.MicroscopicDensity.Coordinates
public import SigmaModel.Proofs.Drift.MicroscopicDensity.Localization
public import SigmaModel.Proofs.Drift.MicroscopicDensity.Taylor
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! # The localized chart integral for DriftMicroscopicDensity, L2503–L2521 -/

public section

open Finset MeasureTheory
open SigmaModel.GaussianCoordinates
open scoped RealInnerProductSpace

namespace SigmaModel.DriftMicroDensity

noncomputable section

variable {s d : ℕ} [NeZero s]

@[expose] def radii (t : ℝ) (z : Free s d) (x : Site s s) : ℝ :=
  t * driftRadiusSq (gauge z) x

@[expose] def keep (δ t : ℝ) (z : Free s d) : Prop :=
  ∀ x, radii t z x < δ

@[expose] def cutoff (δ t : ℝ) (z : Free s d) : ℝ :=
  open Classical in if keep δ t z then 1 else 0

@[expose] def longitudinal (t : ℝ) (z : Free s d) : ℝ :=
  let R := driftRadiusSq (gauge z)
  let q := radii t z
  t * (∑ x, ∑ i : Fin 2, (R x - R (x + step s s i)) ^ 2 *
    ((height (q x) + height (q (x + step s s i))) ^ 2)⁻¹) / 2

@[expose] def correction (t : ℝ) (z : Free s d) : ℝ :=
  logArea d (radii t z) - longitudinal t z

theorem continuous_radii (t : ℝ) : Continuous (radii (s := s) (d := d) t) := by
  unfold radii driftRadiusSq
  exact continuous_pi fun x => continuous_const.mul
    (continuous_finsetSum _ fun i _ => (((continuous_apply (x, i)).comp continuous_gauge).pow 2))

theorem measurable_correction (t : ℝ) : Measurable (correction (s := s) (d := d) t) := by
  change Measurable (fun z : Free s d => correction t z)
  dsimp only [correction, logArea, heightMean, longitudinal, height, radii, driftRadiusSq]
  have hg := continuous_gauge (s := s) (d := d)
  fun_prop

theorem measurable_cutoff (δ t : ℝ) : Measurable (cutoff (s := s) (d := d) δ t) := by
  have h : {z : Free s d | keep δ t z} =
      ⋂ x : Site s s, {z : Free s d | radii t z x < δ} := by ext z; simp [keep]
  exact Measurable.ite (h ▸ MeasurableSet.iInter fun x => measurableSet_lt
    ((continuous_apply x).comp (continuous_radii t)).measurable measurable_const)
    measurable_const measurable_const

private theorem radius_scale (t : ℝ) (ht : 0 ≤ t) (z : Free s d) (x : Site s s) :
    ‖driftMeanGauge (Real.sqrt t • z) x‖ ^ 2 = radii t z x := by
  rw [← gauge_unflatten, radius_unflatten, gauge_smul]
  simp only [driftRadiusSq, radii, Pi.smul_apply, smul_eq_mul, mul_pow, Real.sq_sqrt ht, mul_sum]

private theorem chart_distance {u v : Amb d} :
    ‖driftChart u - driftChart v‖ ^ 2 =
      (height (‖u‖ ^ 2) - height (‖v‖ ^ 2)) ^ 2 + ‖u - v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, EuclideanSpace.norm_sq_eq (u - v)]
  simp [driftChart, height, Real.norm_eq_abs, sq_abs]

private theorem transverse_scaled {t : ℝ} (ht : 0 ≤ t) (z : Free s d) :
    (∑ x : Site s s, ∑ i : Fin 2,
      ‖driftMeanGauge (Real.sqrt t • z) (x + step s s i) -
        driftMeanGauge (Real.sqrt t • z) x‖ ^ 2) / 2 = t * quadratic z := by
  simp_rw [← gauge_unflatten]
  rw [← quadratic_edges, quadratic_smul, Real.sq_sqrt ht]

private theorem chart_along_mean (z : Free s d) :
    ∑ x : Site s s, driftChart (driftMeanGauge z x) =
      (∑ x : Site s s, height (‖driftMeanGauge z x‖ ^ 2)) •
        (EuclideanSpace.single 0 1 : Amb (d + 1)) := by
  apply WithLp.ofLp_injective
  funext i
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [driftChart, height]
  · simp only [driftChart, Fin.cons_succ, WithLp.ofLp_smul, Pi.smul_apply,
      EuclideanSpace.single, PiLp.single_apply, Fin.succ_ne_zero, ite_false, smul_zero]
    change (∑ x : Site s s, (driftMeanGauge z x).ofLp j) = 0
    simp_rw [← gauge_unflatten]
    exact gauge_sum_zero z j

private theorem mean_cutoff {δ t : ℝ} (hδ : δ < 1) (ht : 0 ≤ t) (z : Free s d)
    (hchart : ∀ x, ‖driftMeanGauge (Real.sqrt t • z) x‖ < 1) :
    nearMean (height δ) (fun x => driftChart (driftMeanGauge (Real.sqrt t • z) x)) ↔
      keep δ t z := by
  have hh (x : Site s s) : 0 < height (radii t z x) := by
    rw [← radius_scale t ht, height]
    exact Real.sqrt_pos.2 (by
      nlinarith [hchart x, norm_nonneg (driftMeanGauge (Real.sqrt t • z) x)])
  have hp : 0 < ∑ x, height (radii t z x) :=
    sum_pos (fun x _ => hh x) univ_nonempty
  have hm := chart_along_mean (Real.sqrt t • z)
  simp_rw [radius_scale t ht] at hm
  unfold nearMean keep
  rw [hm]
  apply forall_congr'
  intro x
  rw [norm_smul, real_inner_smul_left, Real.norm_eq_abs, abs_of_pos hp]
  have he : ⟪(EuclideanSpace.single 0 1 : Amb (d + 1)),
      driftChart (driftMeanGauge (Real.sqrt t • z) x)⟫ = height (radii t z x) := by
    rw [EuclideanSpace.inner_single_left]
    simp only [RCLike.conj_to_real, one_mul, driftChart, Fin.cons_zero, height, radius_scale t ht]
  rw [he, show ‖(EuclideanSpace.single 0 1 : Amb (d + 1))‖ = 1 by simp, mul_one,
    mul_comm (height δ), mul_lt_mul_iff_right₀ hp]
  rw [height, height, Real.sqrt_lt_sqrt_iff (by linarith : 0 ≤ 1 - δ)]
  constructor <;> intro h <;> linarith

private theorem keep_in_chart {δ t : ℝ} (hδ : δ < 1) (ht : 0 ≤ t) (z : Free s d)
    (h : keep δ t z) : ∀ x, ‖driftMeanGauge (Real.sqrt t • z) x‖ < 1 := by
  intro x
  have hx : ‖driftMeanGauge (Real.sqrt t • z) x‖ ^ 2 < 1 :=
    (radius_scale t ht z x).trans_lt ((h x).trans hδ)
  nlinarith [norm_nonneg (driftMeanGauge (Real.sqrt t • z) x)]

private theorem energy_scaled {t δ : ℝ} (ht : 0 < t) (hδ : δ < 1) (z : Free s d)
    (h : keep δ t z) :
    t⁻¹ * spinEnergy (fun x => driftChart (driftMeanGauge (Real.sqrt t • z) x)) =
      quadratic z + longitudinal t z := by
  let q := radii t z
  let R := driftRadiusSq (gauge z)
  have hp (x : Site s s) : 0 < height (q x) :=
    Real.sqrt_pos.2 (sub_pos.mpr ((h x).trans hδ))
  have he (x y : Site s s) :
      (height (q x) - height (q y)) ^ 2 =
        t ^ 2 * ((R x - R y) ^ 2 * ((height (q x) + height (q y)) ^ 2)⁻¹) := by
    have hx : height (q x) ^ 2 = 1 - q x :=
      Real.sq_sqrt (sub_nonneg.mpr ((h x).trans hδ).le)
    have hy : height (q y) ^ 2 = 1 - q y :=
      Real.sq_sqrt (sub_nonneg.mpr ((h y).trans hδ).le)
    have hb : height (q x) - height (q y) = -t * (R x - R y) /
        (height (q x) + height (q y)) := by
      rw [eq_div_iff (add_pos (hp x) (hp y)).ne',
        show (height (q x) - height (q y)) * (height (q x) + height (q y)) =
          height (q x) ^ 2 - height (q y) ^ 2 by ring, hx, hy]
      dsimp [q, R, radii]
      ring
    conv_lhs => rw [hb]
    rw [div_pow, div_eq_mul_inv, mul_pow, neg_sq]
    ring
  simp_rw [spinEnergy, chart_distance, radius_scale t ht.le, sum_add_distrib]
  dsimp only [q, R] at he
  simp_rw [he, ← mul_sum]
  have htr := transverse_scaled ht.le z
  simp only [longitudinal]
  have hrev (x : Site s s) (i : Fin 2) :
      (R (x + step s s i) - R x) ^ 2 *
          ((height (q (x + step s s i)) + height (q x)) ^ 2)⁻¹ =
        (R x - R (x + step s s i)) ^ 2 *
          ((height (q x) + height (q (x + step s s i))) ^ 2)⁻¹ := by
    rw [add_comm (height (q (x + step s s i))), ← neg_sub, neg_sq]
  dsimp only [q, R] at *
  simp_rw [hrev]
  rw [show ∀ a b : ℝ, (a + b) / 2 = a / 2 + b / 2 by intro a b; ring, htr]
  field_simp [ht.ne']
  ring

private theorem area_scaled {t δ : ℝ} (ht : 0 ≤ t) (hδ : δ < 1) (z : Free s d)
    (h : keep δ t z) : driftMeanChartWeight (driftMeanGauge (Real.sqrt t • z)) =
      Real.exp (logArea d (radii t z)) := by
  have hp (x : Site s s) : 0 < 1 - radii t z x := sub_pos.mpr ((h x).trans hδ)
  have hm : 0 < heightMean (radii t z) := by
    unfold heightMean
    exact mul_pos (by positivity) (sum_pos (fun x _ => Real.sqrt_pos.2 (hp x)) univ_nonempty)
  have hc : (Fintype.card (Site s s) : ℝ) = (s : ℝ) ^ 2 := by
    simp [Fintype.card_prod, ZMod.card, pow_two]
  rw [logArea, Real.exp_add, Real.exp_nat_mul, Real.exp_log hm]
  rw [show -(∑ i, Real.log (1 - radii t z i)) / 2 =
      ∑ i, -Real.log (1 - radii t z i) / 2 by
    simp only [div_eq_mul_inv, ← sum_neg_distrib, ← sum_mul]]
  rw [Real.exp_sum]
  simp only [driftMeanChartWeight, radius_scale t ht, heightMean, height, hc]
  congr 1
  refine prod_congr rfl fun x _ => ?_
  rw [neg_div, ← Real.log_sqrt (hp x).le, Real.exp_neg, Real.exp_log (Real.sqrt_pos.2 (hp x))]

theorem scaled_localWeight {δ t : ℝ} (hδ : δ < 1) (ht : 0 < t) (z : Free s d) :
    (open Classical in
      if ∀ x, ‖driftMeanGauge (Real.sqrt t • z) x‖ < 1 then
        localWeight (height δ) t (fun x => driftChart (driftMeanGauge (Real.sqrt t • z) x)) *
          driftMeanChartWeight (driftMeanGauge (Real.sqrt t • z))
      else 0) = cutoff δ t z * Real.exp (-quadratic z + correction t z) := by
  classical
  by_cases hc : ∀ x, ‖driftMeanGauge (Real.sqrt t • z) x‖ < 1
  · rw [ite_eq_left hc, localWeight, mean_cutoff hδ ht.le z hc, cutoff]
    by_cases h : keep δ t z
    · rw [ite_eq_left h, ite_eq_left h, one_mul, area_scaled ht.le hδ z h, ← Real.exp_add,
        energy_scaled ht hδ z h, correction]
      congr 1
      ring
    · simp [h]
  · rw [ite_eq_right hc, cutoff, ite_eq_right (fun h => hc (keep_in_chart hδ ht.le z h)), zero_mul]

end

end SigmaModel.DriftMicroDensity
