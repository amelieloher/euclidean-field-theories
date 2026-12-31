module

public import KPZ.Proofs.Sec05.Energy.Translation
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Calculus
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Measurable
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Mixing
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean

/-! The averaged gradient estimate for Lemma 10.7, in the proof of that lemma. -/

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace KPZ.Spread

open Foundations Foundations.HeightHeat Energy

private theorem integrable_displacement {b : ℝ} (hb : 0 < b) {h : Height}
    (hh : ∃ C : ℝ, ∀ x, |h x| ≤ C) (y : Plane) :
    Integrable (fun x : Plane => x - y) (maximiser b h y) := by
  have := (smoothedHeightCalculus h hh b hb).1 y
  have hi := ((smoothedHeightCalculus h hh b hb).2.2.2.2.2.2.1 y).1
  apply (hi.add (integrable_const 1)).mono' (continuous_id.sub continuous_const).aestronglyMeasurable
  exact ae_of_all _ fun x => by
    dsimp
    nlinarith [sq_nonneg (‖x - y‖ - 1)]

@[expose] public noncomputable def meanDisplacement (b : ℝ) (h : Height) (y : Plane) : Plane :=
  ∫ x, x - y ∂maximiser b h y

public theorem measurable_meanDisplacement (b : ℝ) :
    Measurable (fun p : Height × Plane => meanDisplacement b p.1 p.2) := by
  let D (p : (Height × Plane) × Plane) :=
    heatKernel b (p.1.2 - p.2) * Real.exp (p.1.1 p.2 - smoothedHeight b p.1.1 p.1.2)
  have hD : Measurable D := by
    have hF := maximiserMeasurable.1.comp
      ((measurable_const.prodMk measurable_fst.fst).prodMk measurable_fst.snd :
        Measurable (fun p : (Height × Plane) × Plane => ((b, p.1.1), p.1.2)))
    have he : Measurable (fun p : (Height × Plane) × Plane => p.1.1 p.2) :=
      continuous_eval.measurable.comp (measurable_fst.fst.prodMk measurable_snd)
    have hk : Measurable (fun p : (Height × Plane) × Plane => heatKernel b (p.1.2 - p.2)) := by
      unfold heatKernel
      fun_prop
    exact hk.mul (he.sub hF).exp
  have hme : Measurable (fun p : (Height × Plane) × Plane =>
      (ENNReal.ofReal (D p)).toReal • (p.2 - p.1.2)) :=
    hD.ennreal_ofReal.ennreal_toReal.smul (measurable_snd.sub measurable_fst.snd)
  convert (hme.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure Plane))).measurable using 1
  funext p
  unfold meanDisplacement maximiser
  exact integral_withDensity_eq_integral_toReal_smul (hD.comp measurable_prodMk_left).ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) (fun x => x - p.2)

private theorem deriv_eq_mean {b : ℝ} (hb : 0 < b) {h : Height}
    (hh : ∃ C : ℝ, ∀ x, |h x| ≤ C) (y z : Plane) :
    fderiv ℝ (smoothedHeight b h) y z = b⁻¹ * ⟪meanDisplacement b h y, z⟫ := by
  rw [(smoothedHeightCalculus h hh b hb).2.2.2.2.2.1, meanDisplacement]
  congr 1
  simpa only [innerSL_apply_apply, real_inner_comm] using
    (ContinuousLinearMap.integral_comp_comm (innerSL ℝ z) (integrable_displacement hb hh y))

private theorem meanDisplacement_shift {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    {b : ℝ} (hb : 0 < b) {h : Height} (hh : IsPeriodic l h) (y : Plane) :
    meanDisplacement b h y = meanDisplacement b (translateHeight y h) 0 := by
  apply ext_inner_right ℝ
  intro z
  have hh' : IsPeriodic l (translateHeight y h) := by
    intro a ha x
    simp only [translateHeight_apply, ← add_assoc, hh a ha]
  have hi := integrable_displacement hb (KPZ.Foundations.Tools.bounded_of_periodic hl hlt (h :=
    h) hh) y
  have hi' := integrable_displacement hb (KPZ.Foundations.Tools.bounded_of_periodic hl hlt (h :=
    _) hh') 0
  unfold meanDisplacement
  rw [real_inner_comm z _, real_inner_comm z _]
  change (innerSL ℝ z) (∫ x, x - y ∂maximiser b h y) =
    (innerSL ℝ z) (∫ x, x - 0 ∂maximiser b (translateHeight y h) 0)
  rw [← (innerSL ℝ z).integral_comp_comm hi, ← (innerSL ℝ z).integral_comp_comm hi']
  simp only [sub_zero]
  exact integral_shifted_maximiser hl hlt hb hh y (innerSL ℝ z)

private theorem mean_bound {b B : ℝ} (hb : 0 < b) {h : Height}
    (hh : ∃ C : ℝ, ∀ x, |h x| ≤ C) (y : Plane)
    (hm : ‖fderiv ℝ (smoothedHeight b h) y‖ ≤ B) :
    ‖meanDisplacement b h y‖ ≤ b * B := by
  let w := meanDisplacement b h y
  have hd := deriv_eq_mean hb hh y w
  have hop := (fderiv ℝ (smoothedHeight b h) y).le_opNorm w
  change ‖w‖ ≤ b * B
  by_cases hw : w = 0
  · simpa only [hw, norm_zero] using mul_nonneg hb.le ((norm_nonneg _).trans hm)
  rw [hd, real_inner_self_eq_norm_sq, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hop
  have hk := mul_le_mul_of_nonneg_right hm (norm_nonneg w)
  have h' := mul_le_mul_of_nonneg_left (hop.trans hk) hb.le
  rw [← mul_assoc, mul_inv_cancel₀ hb.ne', one_mul] at h'
  exact le_of_mul_le_mul_right (by simpa only [pow_two, mul_assoc] using h') (norm_pos_iff.mpr hw)

public theorem integrable_mean {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
    (hl : 0 < l) (hlt : l < ⊤) {μ : Measure Height} (hμ : IsStationaryLaw η d v l μ)
    {b : ℝ} (hb : 1 ≤ b) :
    (∀ᵐ h : Height ∂μ, Integrable id (maximiser b h 0)) ∧
      Integrable (fun h => ‖meanDisplacement b h 0‖) μ := by
  have := hμ.1
  have hb' : 0 < b := zero_lt_one.trans_le hb
  obtain ⟨C, c, _, hmix⟩ := smoothedHeightMixing l hl hlt
  constructor
  · filter_upwards [hμ.2.1] with h hh
    change Integrable (fun x : Plane => x) (maximiser b h 0)
    simpa only [sub_zero] using integrable_displacement hb'
      (KPZ.Foundations.Tools.bounded_of_periodic hl hlt (h := h) hh.1) 0
  · apply (integrable_const (b * (C * Real.exp (-c * b)))).mono'
      ((measurable_meanDisplacement b).comp (measurable_id.prodMk measurable_const)).norm.aestronglyMeasurable
    filter_upwards [hμ.2.1] with h hh
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    exact mean_bound hb' (KPZ.Foundations.Tools.bounded_of_periodic hl hlt (h := h) hh.1) 0 (hmix
      b hb h hh.1 0 0).2.1

private theorem segment_bound {b : ℝ} (hb : 0 < b) {h : Height}
    (hh : ∃ C : ℝ, ∀ x, |h x| ≤ C) (z : Plane) :
    |smoothedHeight b h z - smoothedHeight b h 0| ≤
      (‖z‖ / b) * ∫ t in (0 : ℝ)..1, ‖meanDisplacement b h (t • z)‖ := by
  let f := smoothedHeight b h
  have hf := (smoothedHeightCalculus h hh b hb).2.1
  let g (t : ℝ) := fderiv ℝ f (t • z) z
  have hgc : Continuous g := (hf.continuous_fderiv (by simp)).comp
    (continuous_id.smul continuous_const) |>.clm_apply continuous_const
  have hd (t : ℝ) : HasDerivAt (fun r : ℝ => f (r • z)) (g t) t := by
    have H := ((hf.differentiable (by simp)) (t • z)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).smul_const z)
    change HasDerivAt (f ∘ fun r : ℝ => r • z) _ t at H
    rw [one_smul] at H
    exact H
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (hgc.intervalIntegrable 0 1)
  simp only [one_smul, zero_smul] at he
  change |f z - f 0| ≤ _
  rw [← he, ← Real.norm_eq_abs]
  calc
    ‖∫ t in (0 : ℝ)..1, g t‖ ≤ ∫ t in (0 : ℝ)..1, ‖g t‖ :=
      intervalIntegral.norm_integral_le_integral_norm (by norm_num)
    _ ≤ _ := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_mono_on (by norm_num) (hgc.norm.intervalIntegrable 0 1)
      · have hm : Continuous (fun t : ℝ => ‖meanDisplacement b h (t • z)‖) := by
          have H (t : ℝ) : ‖meanDisplacement b h (t • z)‖ =
              b * ‖fderiv ℝ f (t • z)‖ := by
            refine le_antisymm (mean_bound hb hh _ le_rfl) ?_
            rw [← le_div_iff₀' hb]
            apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
            intro e
            rw [show fderiv ℝ f (t • z) e = _ from deriv_eq_mean hb hh _ e,
              Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr hb.le), div_eq_inv_mul]
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (inv_nonneg.mpr hb.le)
          simp_rw [H]
          exact continuous_const.mul (((hf.continuous_fderiv (by simp)).comp
            (continuous_id.smul continuous_const)).norm)
        exact (continuous_const.mul hm).intervalIntegrable 0 1
      · intro t _
        rw [show g t = _ from deriv_eq_mean hb hh _ z, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (inv_nonneg.mpr hb.le)]
        calc
          _ ≤ b⁻¹ * (‖meanDisplacement b h (t • z)‖ * ‖z‖) :=
            mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (inv_nonneg.mpr hb.le)
          _ = _ := by ring

public theorem averaged_segment {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
    (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    {μ : Measure Height} (hμ : IsStationaryLaw η d v l μ) (hI : StationaryInvariance.Stmt)
    {b : ℝ} (hb : 1 ≤ b) (z : Plane)
    (hi : Integrable (fun h : Height => |smoothedHeight b h z - smoothedHeight b h 0|) μ) :
    (∫ h, |smoothedHeight b h z - smoothedHeight b h 0| ∂μ) ≤
      ‖z‖ / b * ∫ h, ‖meanDisplacement b h 0‖ ∂μ := by
  have := hμ.1
  have hb' : 0 < b := zero_lt_one.trans_le hb
  let ν := (volume : Measure ℝ).restrict (Ioc 0 1)
  let F (q : Height × ℝ) := ‖meanDisplacement b q.1 (q.2 • z)‖
  have hF : Measurable F := ((measurable_meanDisplacement b).comp
    (measurable_fst.prodMk (measurable_snd.smul measurable_const))).norm
  obtain ⟨C, c, _, hmix⟩ := smoothedHeightMixing l hl hlt
  have hFi : Integrable F (μ.prod ν) := by
    refine (integrable_const (b * (C * Real.exp (-c * b)))).mono' hF.aestronglyMeasurable ?_
    apply (Measure.ae_prod_iff_ae_ae
      (hF.norm measurableSet_Iic)).2
    filter_upwards [hμ.2.1] with h hh
    exact ae_of_all _ fun t => by
      change ‖‖meanDisplacement b h (t • z)‖‖ ≤ _
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      exact mean_bound hb' (KPZ.Foundations.Tools.bounded_of_periodic hl hlt (h := h) hh.1) _
        (hmix b hb h hh.1 _ 0).2.1
  have hshift (t : ℝ) : (∫ h, F (h, t) ∂μ) = ∫ h, ‖meanDisplacement b h 0‖ ∂μ := by
    calc
      _ = ∫ h, ‖meanDisplacement b (translateHeight (t • z) h) 0‖ ∂μ := by
        apply integral_congr_ae
        filter_upwards [hμ.2.1] with h hh
        exact congrArg norm (meanDisplacement_shift hl hlt hb' hh.1 (t • z))
      _ = _ := by
        have hm : Measurable (fun h : Height => ‖meanDisplacement b h 0‖) :=
          ((measurable_meanDisplacement b).comp (measurable_id.prodMk measurable_const)).norm
        rw [← integral_map (f := fun h : Height => ‖meanDisplacement b h 0‖)
          (measurable_translateHeight _).aemeasurable hm.aestronglyMeasurable]
        rw [map_translateHeight hI hd hv hdl hlt hμ]
  calc
    _ ≤ ∫ h, (‖z‖ / b) * (∫ t, F (h, t) ∂ν) ∂μ := by
      refine integral_mono_ae hi (hFi.integral_prod_left.const_mul _) ?_
      filter_upwards [hμ.2.1] with h hh
      simpa only [F, ν, intervalIntegral.integral_of_le (zero_le_one' ℝ)] using
        segment_bound hb' (KPZ.Foundations.Tools.bounded_of_periodic hl hlt (h := h) hh.1) z
    _ = _ := by
      rw [integral_const_mul, integral_integral_swap hFi]
      simp_rw [hshift]
      simp [ν]

end KPZ.Spread
