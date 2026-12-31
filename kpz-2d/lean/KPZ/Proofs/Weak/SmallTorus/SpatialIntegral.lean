module

public import KPZ.Statements.Sec08.Moments
public import KPZ.Proofs.Sec08.Resolvent.SpatialTime
import KPZ.Proofs.Sec08.MomentKernels.DriftIntegral
public import KPZ.Proofs.Sec08.MomentKernels.RowMargin
import KPZ.Proofs.Sec08.Resolvent.Convolution
import KPZ.Proofs.Sec08.Resolvent.Mollifier
import KPZ.Proofs.Sec08.Resolvent.HeatKernel
import KPZ.Proofs.Sec08.Resolvent.HeatPeriodization
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import KPZ.Proofs.Common.Lattice
import KPZ.Proofs.Weak.SmallTorus.HeatBounds
import KPZ.Proofs.Weak.SmallTorus.Convolution
import KPZ.Proofs.Weak.SmallTorus.HeatCell
import KPZ.Proofs.Weak.SmallTorus.DriftHeat
import KPZ.Proofs.Weak.SmallTorus.DriftIntegral

/-!
# The spatial logarithm of the first-interaction integral

Copy of `lean/KPZ/Proofs/Sec08/MomentKernels/SpatialIntegral.lean` (original paper)
for tori of side `1 ≤ l` in place of `4 ≤ l`, in the namespace `KPZ.SmallTorus` under the
same names, for paper 1, Lemma A.4 (`l.de.pairs`). The
hypothesis on `l` enters only through `KPZ.SmallTorus.resolvent_shifted_heat_bounds`
(`Proofs/Weak/SmallTorus/HeatBounds.lean`), which has the same conclusion for `1 ≤ l`.

The short-time cutoff bound, the early dyadic sum of the drifted heat kernel,
and the integral of the (1/s) envelope give Step 5 of the proof of Lemma 8.4.
-/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.SmallTorus

public theorem moments_heatAverage_le_inv (η : Mollifier) {l : ℝ≥0∞} (hl : 1 ≤ l)
    {d s : ℝ} (hd : 0 < d) (hs : 0 < s) (hs₄ : s ≤ 4) (x : Plane) :
    resolventHeatAverage η d l s x ≤ ENNReal.ofReal (7 / s) := by
  unfold resolventHeatAverage
  rw [resolvent_periodized_convolution η hl hd hs]
  calc
    _ ≤ ∫⁻ y, ENNReal.ofReal (rescale d η.autocorr y) * ENNReal.ofReal (7 / s) := by
      exact lintegral_mono fun y =>
        mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (moments_heat_pointwise_le hl hs hs₄ _))
    _ = _ := by
      rw [lintegral_mul_const _ (resolvent_continuous_rescale_autocorr η d).measurable.ennreal_ofReal,
        resolvent_lintegral_rescale_autocorr η hd, one_mul]

private theorem moments_interaction_cutoff_interval (η : Mollifier) {l : ℝ≥0∞} (hl : 1 ≤ l)
    {d : ℝ} (hd : 0 < d) (hdl : ENNReal.ofReal d ≤ l) (x α : Plane) :
    (∫⁻ s in Ioc 0 (d ^ 2), resolventHeatAverage η d l s (x + s • α)) ≤
      ENNReal.ofReal (η.autocorr 0) := by
  calc
    _ ≤ ∫⁻ _ in Ioc 0 (d ^ 2), ENNReal.ofReal (rescale d η.autocorr 0) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact (moments_convolution_min hl η hd hs.1 hdl _).trans
        (ENNReal.ofReal_le_ofReal (min_le_left _ _))
    _ = _ := by
      rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
        ← ENNReal.ofReal_mul (resolvent_rescale_autocorr_nonneg η _)]
      simp only [rescale, smul_zero]
      congr 1
      field_simp

private theorem moments_interaction_early_interval (η : Mollifier) {l : ℝ≥0∞} (hl : 1 ≤ l)
    {d T : ℝ} (hd : 0 < d) (hT : 0 < T) (hT₂ : T ≤ 2) (x α : Plane)
    (hu : d ≤ torusNorm l x) (hTu : T ≤ (torusNorm l x / 2) ^ 2) :
    (∫⁻ s in Ioc 0 T, resolventHeatAverage η d l s (x + s • α)) ≤ ENNReal.ofReal 8192 := by
  let ρ (y : Plane) := ENNReal.ofReal (rescale d η.autocorr y)
  let p (s : ℝ) (y : Plane) := moments_cellHeat l (2 * s) (x - y + s • α)
  have hρ : Measurable ρ := (resolvent_continuous_rescale_autocorr η d).measurable.ennreal_ofReal
  let _ : Countable (lattice l) := KPZ.countable_lattice l
  have hp : Measurable (fun q : ℝ × Plane => p q.1 q.2) := by
    change Measurable (fun q : ℝ × Plane => ∑' β : lattice l,
      ENNReal.ofReal (heatKernel (2 * q.1) (x - q.2 + q.1 • α + β)))
    refine Measurable.tsum fun β => ?_
    have hm : Measurable (fun q : ℝ × Plane => (2 * q.1, x - q.2 + q.1 • α + (β : Plane))) :=
      (measurable_fst.const_mul _).prodMk (((measurable_const.sub measurable_snd).add
        (measurable_fst.smul measurable_const)).add_const _)
    exact (resolvent_measurable_heatKernel.comp hm).ennreal_ofReal
  have hm : Measurable (fun q : ℝ × Plane => ρ q.2 * p q.1 q.2) :=
    (hρ.comp measurable_snd).mul hp
  have he (s : ℝ) (hs : s ∈ Ioc 0 T) : resolventHeatAverage η d l s (x + s • α) =
      ∫⁻ y, ρ y * p s y := by
    rw [resolventHeatAverage, resolvent_periodized_convolution η hl hd hs.1]
    apply lintegral_congr
    intro y
    have hs₂ : 0 < 2 * s := mul_pos two_pos hs.1
    simp only [p, ρ, moments_cellHeat_ofReal hl hs₂]
    rw [show x + s • α - y = x - y + s • α by abel]
  calc
    _ = ∫⁻ s in Ioc 0 T, ∫⁻ y, ρ y * p s y :=
      lintegral_congr_ae ((ae_restrict_mem measurableSet_Ioc).mono he)
    _ = ∫⁻ y, ∫⁻ s in Ioc 0 T, ρ y * p s y := lintegral_lintegral_swap hm.aemeasurable
    _ ≤ ∫⁻ y, ρ y * ENNReal.ofReal 8192 := by
      apply lintegral_mono
      intro y
      have hp' : Measurable (fun s => p s y) := hp.comp (measurable_id.prodMk measurable_const)
      change (∫⁻ s in Ioc 0 T, ρ y * p s y) ≤ ρ y * _
      rw [lintegral_const_mul _ hp']
      by_cases hy : d / 4 < ‖y‖
      · simp only [ρ, resolvent_rescale_autocorr_vanishes η hd hy, ENNReal.ofReal_zero, zero_mul, le_rfl]
      have hdist : torusNorm l x / 2 ≤ torusNorm l (x - y) := by
        have h := Metric.infDist_le_infDist_add_dist (x := x) (y := x - y) (s := lattice l)
        rw [dist_eq_norm, sub_sub_cancel] at h
        change torusNorm l x ≤ torusNorm l (x - y) + ‖y‖ at h
        linarith only [h, hu, hd, not_lt.mp hy]
      have hu₀ : 0 < torusNorm l (x - y) := by linarith only [hd, hu, hdist]
      exact mul_le_mul' le_rfl (moments_heat_drift_early hl hT hT₂ (x - y) α hu₀
        (hTu.trans (pow_le_pow_left₀ (by linarith only [hd, hu]) hdist 2)))
    _ = _ := by rw [lintegral_mul_const _ hρ, resolvent_lintegral_rescale_autocorr η hd, one_mul]

private theorem moments_unit_log_profile (d : ℝ) (l : ℝ≥0∞) (t : ℝ) (x : Plane) :
    1 ≤ logProfile d l t x := le_add_of_nonneg_right (le_max_left _ _)

private theorem moments_integral_inv_log {D T : ℝ} (hD : 0 < D) (hDT : D < T) :
    (∫⁻ s in Ioo D T, ENNReal.ofReal (7 / s)) = ENNReal.ofReal (7 * Real.log (T / D)) := by
  have hi : IntervalIntegrable (fun s : ℝ => s⁻¹) volume D T :=
    (continuousOn_id.inv₀ (fun s hs => by
      rw [uIcc_of_le hDT.le] at hs
      exact (hD.trans_le hs.1).ne')).intervalIntegrable
  have hi' := hi.const_mul (7 : ℝ)
  rw [Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := (volume : Measure ℝ)))]
  have he (s : ℝ) : 7 / s = 7 * s⁻¹ := by ring
  simp_rw [he]
  rw [← ofReal_integral_eq_lintegral_ofReal hi'.1
    (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        exact mul_nonneg (by norm_num) (inv_nonneg.mpr (hD.trans hs.1).le)),
    ← intervalIntegral.integral_of_le hDT.le, intervalIntegral.integral_const_mul,
    integral_inv_of_pos hD (hD.trans hDT)]

private theorem moments_interaction_log_interval (η : Mollifier) {l : ℝ≥0∞} (hl : 1 ≤ l)
    {d t : ℝ} (hd : 0 < d) (ht : 0 < t) (ht₄ : t ≤ 4) (x α : Plane) :
    (∫⁻ s in Ioo ((max d (torusNorm l x / 2)) ^ 2) (t / 2),
        resolventHeatAverage η d l s (x + s • α)) ≤
      ENNReal.ofReal (14 * (Real.log 3 + max 0 (Real.log (Real.sqrt t / (d + torusNorm l x))))) := by
  let u := torusNorm l x
  let D := max d (u / 2)
  have hD : 0 < D := hd.trans_le (le_max_left _ _)
  have hdu : 0 < d + u := add_pos_of_pos_of_nonneg hd Metric.infDist_nonneg
  have hc : d + u ≤ 3 * D := by linarith only [le_max_left d (u / 2), le_max_right d (u / 2)]
  change (∫⁻ s in Ioo (D ^ 2) (t / 2), _) ≤ _
  by_cases htD : D ^ 2 < t / 2
  · have hh : Real.log ((t / 2) / D ^ 2) ≤
        2 * (Real.log 3 + max 0 (Real.log (Real.sqrt t / (d + u)))) := by
      calc
        _ ≤ Real.log (t / D ^ 2) := Real.log_le_log (by positivity)
          (div_le_div_of_nonneg_right (by linarith) (sq_nonneg _))
        _ = 2 * Real.log (Real.sqrt t / D) := by
          rw [show t / D ^ 2 = (Real.sqrt t / D) ^ 2 by rw [div_pow, Real.sq_sqrt ht.le],
            Real.log_pow, Nat.cast_ofNat]
        _ ≤ 2 * Real.log (3 * (Real.sqrt t / (d + u))) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply Real.log_le_log (by positivity)
          rw [← mul_div_assoc, div_le_div_iff₀ hD hdu]
          simpa only [mul_assoc, mul_comm, mul_left_comm] using mul_le_mul_of_nonneg_left hc
            (Real.sqrt_nonneg t)
        _ ≤ _ := by
          rw [Real.log_mul (by norm_num) (by positivity)]
          gcongr
          exact le_max_right _ _
    calc
      _ ≤ ∫⁻ s in Ioo (D ^ 2) (t / 2), ENNReal.ofReal (7 / s) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        exact moments_heatAverage_le_inv η hl hd ((by positivity : 0 < D ^ 2).trans hs.1)
          (by linarith [hs.2]) _
      _ = ENNReal.ofReal (7 * Real.log ((t / 2) / (D ^ 2))) :=
        moments_integral_inv_log (by positivity) htD
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith only [hh])
  · rw [Ioo_eq_empty_of_le (le_of_not_gt htD), Measure.restrict_empty, lintegral_zero_measure]
    exact zero_le

private theorem moments_autocorr_zero_nonneg (η : Mollifier) : 0 ≤ η.autocorr 0 := by
  simpa only [rescale, one_pow, inv_one, smul_zero, one_mul] using
    resolvent_rescale_autocorr_nonneg η (d := 1) 0

public theorem moments_interaction_first_half (η : Mollifier) {l : ℝ≥0∞} (hl : 1 ≤ l)
    {d t : ℝ} (hd : 0 < d) (hdl : ENNReal.ofReal d ≤ l) (ht : 0 < t) (ht₄ : t ≤ 4)
    (x α : Plane) :
    (∫⁻ s in Ioo 0 (t / 2), resolventHeatAverage η d l s (x + s • α)) ≤
      ENNReal.ofReal ((η.autocorr 0 + 8192 + 14 * (1 + Real.log 3)) * logProfile d l t x) := by
  let u := torusNorm l x
  let D := max d (u / 2)
  let T := min (t / 2) ((u / 2) ^ 2)
  let A := Ioc 0 (d ^ 2)
  let B := if d ≤ u then Ioc 0 T else (∅ : Set ℝ)
  let C := Ioo (D ^ 2) (t / 2)
  let F (s : ℝ) := resolventHeatAverage η d l s (x + s • α)
  have hu : 0 ≤ u := Metric.infDist_nonneg
  have hcover : Ioo (0 : ℝ) (t / 2) ⊆ A ∪ B ∪ C := by
    intro s hs
    by_cases hsd : s ≤ d ^ 2
    · exact Or.inl (Or.inl ⟨hs.1, hsd⟩)
    by_cases hD : u / 2 ≤ d
    · exact Or.inr ⟨by simpa only [D, max_eq_left hD] using lt_of_not_ge hsd, hs.2⟩
    · have hdu : d ≤ u := by linarith only [lt_of_not_ge hD, hu]
      by_cases hsu : s ≤ (u / 2) ^ 2
      · exact Or.inl (Or.inr (by simpa only [B, ite_eq_left hdu] using
          (show s ∈ Ioc 0 T from ⟨hs.1, le_min hs.2.le hsu⟩)))
      · exact Or.inr ⟨by simpa only [D, max_eq_right (lt_of_not_ge hD).le] using lt_of_not_ge hsu, hs.2⟩
  have hA : (∫⁻ s in A, F s) ≤ ENNReal.ofReal (η.autocorr 0) :=
    moments_interaction_cutoff_interval η hl hd hdl x α
  have hB : (∫⁻ s in B, F s) ≤ ENNReal.ofReal 8192 := by
    by_cases hdu : d ≤ u
    · dsimp only [B]
      rw [ite_eq_left hdu]
      exact moments_interaction_early_interval η hl hd
        (lt_min (by positivity) (pow_pos (by linarith only [hd, hdu]) _))
        ((min_le_left _ _).trans (by linarith)) x α hdu (min_le_right _ _)
    · dsimp only [B]
      rw [ite_eq_right hdu, Measure.restrict_empty, lintegral_zero_measure]
      exact zero_le
  have hC : (∫⁻ s in C, F s) ≤
      ENNReal.ofReal (14 * (Real.log 3 + max 0 (Real.log (Real.sqrt t / (d + u))))) :=
    moments_interaction_log_interval η hl hd ht ht₄ x α
  have hP : 1 ≤ logProfile d l t x := moments_unit_log_profile d l t x
  have hη := moments_autocorr_zero_nonneg η
  have hlog : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  calc
    _ ≤ (∫⁻ s in A, F s) + (∫⁻ s in B, F s) + ∫⁻ s in C, F s :=
      (lintegral_mono_set hcover).trans ((lintegral_union_le F _ _).trans
        (add_le_add_left (lintegral_union_le F _ _) _))
    _ ≤ _ := add_le_add (add_le_add hA hB) hC
    _ ≤ _ := by
      rw [← ENNReal.ofReal_add hη (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      unfold logProfile
      nlinarith only [hη, hlog, le_max_left 0 (Real.log (Real.sqrt t / (d + u))),
        mul_nonneg hη (le_max_left 0 (Real.log (Real.sqrt t / (d + u)))),
        mul_nonneg hlog (le_max_left 0 (Real.log (Real.sqrt t / (d + u))))]

private theorem moments_last_half_flip (F : ℝ → ℝ≥0∞) (t : ℝ) :
    (∫⁻ s in Ioo (t / 2) t, F (t - s)) = ∫⁻ s in Ioo 0 (t / 2), F s := by
  let e := ((Homeomorph.neg ℝ).trans (Homeomorph.addLeft t)).toMeasurableEquiv
  have he (s : ℝ) : e s = t - s := by change t + -s = _; rw [sub_eq_add_neg]
  have hpre : e ⁻¹' Ioo 0 (t / 2) = Ioo (t / 2) t := by
    ext s
    simp only [mem_preimage, he, mem_Ioo]
    exact ⟨fun h => ⟨by linarith [h.2], by linarith [h.1]⟩,
      fun h => ⟨by linarith [h.2], by linarith [h.1]⟩⟩
  have hmap : Measure.map e (volume : Measure ℝ) = volume := by
    change Measure.map (fun s : ℝ => t + -s) volume = volume
    simp_rw [← sub_eq_add_neg]
    exact (volume.measurePreserving_sub_left t).map_eq
  have hmap' : Measure.map e (volume.restrict (Ioo (t / 2) t)) =
      volume.restrict (Ioo 0 (t / 2)) := by
    rw [← hpre, ← e.measurableEmbedding.restrict_map, hmap]
  rw [← hmap', e.measurableEmbedding.lintegral_map]
  simp only [he]

private theorem moments_integral_sqrt_inv {t : ℝ} (ht : 0 < t) :
    (∫⁻ s in Ioo 0 t, ENNReal.ofReal (Real.sqrt s)⁻¹) = ENNReal.ofReal (2 * Real.sqrt t) := by
  have hi : IntervalIntegrable (fun s : ℝ => s ^ (-(1 / 2 : ℝ))) volume 0 t :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  simp_rw [Real.sqrt_eq_rpow]
  have hEq : (∫⁻ s in Ioo 0 t, ENNReal.ofReal (s ^ (1 / 2 : ℝ))⁻¹) =
      ∫⁻ s in Ioo 0 t, ENNReal.ofReal (s ^ (-(1 / 2 : ℝ))) := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [Real.rpow_neg hs.1.le]
  rw [hEq, Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := (volume : Measure ℝ))),
    ← ofReal_integral_eq_lintegral_ofReal hi.1
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          exact Real.rpow_nonneg hs.1.le _),
    ← intervalIntegral.integral_of_le ht.le, integral_rpow (Or.inl (by norm_num))]
  rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num,
    Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0), sub_zero]
  congr 1
  ring

private theorem moments_interaction_last_half (η : Mollifier) {l : ℝ≥0∞} (hl : 1 ≤ l)
    {d t lam : ℝ} (hd : 0 < d) (ht : 0 < t) (ht₄ : t ≤ 4) (hlam : 0 ≤ lam) (x α : Plane) :
    (∫⁻ s in Ioo (t / 2) t, moments_rowRatio lam t s *
        resolventHeatAverage η d l s (x + s • α)) ≤ ENNReal.ofReal 28 := by
  let H (s : ℝ) := ENNReal.ofReal (Real.sqrt (t - s))⁻¹
  have hme : Measurable H := by unfold H; fun_prop
  have hpt (s : ℝ) (hs : s ∈ Ioo (t / 2) t) :
      moments_rowRatio lam t s * resolventHeatAverage η d l s (x + s • α) ≤
        ENNReal.ofReal (14 / Real.sqrt t) * H s := by
    have hs₀ : 0 < s := by linarith [hs.1]
    have h₁ := moments_heatAverage_le_inv η hl hd hs₀ (hs.2.le.trans ht₄) (x + s • α)
    have h₂ : 7 / s ≤ 14 / t := by
      apply (div_le_div_iff₀ hs₀ ht).mpr
      linarith only [hs.1]
    have h₃ : moments_rowRatio lam t s ≤ ENNReal.ofReal (Real.sqrt (t / (t - s))) := by
      apply ENNReal.ofReal_le_ofReal
      exact mul_le_of_le_one_left (Real.sqrt_nonneg _)
        (Real.exp_le_one_iff.mpr (by nlinarith only [mul_nonneg hlam hs₀.le]))
    refine (mul_le_mul' h₃ (h₁.trans (ENNReal.ofReal_le_ofReal h₂))).trans_eq ?_
    dsimp only [H]
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
      ← ENNReal.ofReal_mul (by positivity), Real.sqrt_div ht.le]
    congr 1
    have hh := Real.sq_sqrt ht.le
    have hp := Real.sqrt_pos.2 ht
    have hcoef : Real.sqrt t * (14 / t) = 14 / Real.sqrt t := by
      field_simp [hp.ne', ht.ne']
      nlinarith only [hh]
    rw [div_mul_eq_mul_div, hcoef, div_eq_mul_inv]

  refine (lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioo).mono hpt)).trans ?_
  rw [lintegral_const_mul _ hme]
  dsimp only [H]
  rw [moments_last_half_flip (fun s => ENNReal.ofReal (Real.sqrt s)⁻¹) t]
  refine (mul_le_mul' le_rfl (lintegral_mono_set (Ioo_subset_Ioo_right (by linarith : t / 2 ≤ t)))).trans ?_
  rw [moments_integral_sqrt_inv ht, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have he : 14 / Real.sqrt t * (2 * Real.sqrt t) = 28 := by field_simp; norm_num
  rw [he]

public theorem moments_spatial_log_integral (η : Mollifier) :
    ∃ B : ℝ, 0 < B ∧ ∀ {l : ℝ≥0∞}, 1 ≤ l → ∀ {d : ℝ}, 0 < d → ENNReal.ofReal d ≤ l →
      ∀ {lam t : ℝ}, 0 ≤ lam → 0 < t → t ≤ 4 → ∀ x α : Plane,
      (∫⁻ s in Ioo 0 t, moments_rowRatio lam t s *
        resolventHeatAverage η d l s (x + s • α)) ≤ ENNReal.ofReal (B * logProfile d l t x) := by
  let B := η.autocorr 0 + 8192 + 14 * (1 + Real.log 3)
  have hη := moments_autocorr_zero_nonneg η
  have hlog : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hB : 0 < B := by dsimp only [B]; positivity
  refine ⟨2 * B + 28, by positivity, ?_⟩
  intro l hl d hd hdl lam t hlam ht ht₄ x α
  let G (s : ℝ) := resolventHeatAverage η d l s (x + s • α)
  let F (s : ℝ) := moments_rowRatio lam t s * G s
  have hm : Measurable G := by
    have hl₀ : 0 < l := zero_lt_one.trans_le hl
    have harg : Measurable (fun s : ℝ => (s, x + s • α)) :=
      measurable_id.prodMk (measurable_const.add (measurable_id.smul measurable_const))
    exact (moments_heatAverage_measurable η l hd hl₀).comp harg
  have hE (s : ℝ) (hs : s ∈ Ioc 0 (t / 2)) : F s ≤ 2 * G s := by
    have h₁ : Real.sqrt (t / (t - s)) ≤ 2 := by
      have hh : t / (t - s) ≤ 4 := (div_le_iff₀ (by linarith [hs.2])).mpr (by linarith [hs.2])
      have h := Real.sqrt_le_sqrt hh
      rwa [show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h
    have h₂ : Real.exp (-lam * s) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith only [mul_nonneg hlam hs.1.le])
    apply mul_le_mul' _ le_rfl
    change ENNReal.ofReal (Real.exp (-lam * s) * Real.sqrt (t / (t - s))) ≤ 2
    exact (ENNReal.ofReal_le_ofReal ((mul_le_of_le_one_left (Real.sqrt_nonneg _) h₂).trans h₁)).trans_eq
      (ENNReal.ofReal_ofNat 2)
  have hset : Ioo (0 : ℝ) t ⊆ Ioc 0 (t / 2) ∪ Ioo (t / 2) t := by
    intro s hs
    rcases le_or_gt s (t / 2) with h | h
    · exact Or.inl ⟨hs.1, h⟩
    · exact Or.inr ⟨h, hs.2⟩
  have hfirst : (∫⁻ s in Ioc 0 (t / 2), F s) ≤ 2 * ENNReal.ofReal (B * logProfile d l t x) := by
    refine (lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioc).mono hE)).trans ?_
    rw [lintegral_const_mul _ hm, ← Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := (volume : Measure ℝ)))]
    exact mul_le_mul' le_rfl (moments_interaction_first_half η hl hd hdl ht ht₄ x α)
  have hlast : (∫⁻ s in Ioo (t / 2) t, F s) ≤ ENNReal.ofReal 28 :=
    moments_interaction_last_half η hl hd ht ht₄ hlam x α
  have hProfile := moments_unit_log_profile d l t x
  calc
    _ ≤ (∫⁻ s in Ioc 0 (t / 2), F s) + ∫⁻ s in Ioo (t / 2) t, F s :=
      (lintegral_mono_set hset).trans (lintegral_union_le F _ _)
    _ ≤ 2 * ENNReal.ofReal (B * logProfile d l t x) + ENNReal.ofReal 28 := add_le_add hfirst hlast
    _ ≤ _ := by
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_add (by positivity) (by norm_num)]
      apply ENNReal.ofReal_le_ofReal
      nlinarith only [hProfile]

end KPZ.SmallTorus
