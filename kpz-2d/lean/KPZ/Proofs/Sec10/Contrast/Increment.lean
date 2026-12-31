module

import KPZ.Proofs.Common.Covariance
public import KPZ.Statements.Sec10.Defs.Covariance
public import KPZ.Proofs.Sec10.Contrast.Spatial
import KPZ.Proofs.Foundations.Flow.Tools
import KPZ.Proofs.Closed.FoundationsFlowBasic
import KPZ.Proofs.Foundations.Flow.Stationary.Tools
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # The quadratic covariance increment

Use the smoothed-height derivative and Jensen along the segment, as in
Section 10.5. The endpoint moment is transferred by stationarity.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace

namespace KPZ.Contrast

open Foundations

private theorem integral_sq_le {E : Type} [MeasurableSpace E] {Q : Measure E}
    [IsProbabilityMeasure Q] {f : E → ℝ} (hf : MemLp f 2 Q) :
    (∫ x, f x ∂Q) ^ 2 ≤ ∫ x, f x ^ 2 ∂Q := by
  have hn := variance_nonneg (X := f) (μ := Q)
  rw [variance_eq_sub hf] at hn
  exact sub_nonneg.mp hn

private theorem directional_sq {b : ℝ} (hb : 0 < b) (h : Height)
    (hh : ∃ C : ℝ, ∀ x, |h x| ≤ C) (x z : Plane) :
    ENNReal.ofReal ((fderiv ℝ (smoothedHeight b h) x z) ^ 2) ≤
      ENNReal.ofReal (‖z‖ ^ 2 / b ^ 2) * liftedSecondMoment b x h := by
  have hc := smoothedHeightCalculus h hh b hb
  let m := maximiser b h x
  let : IsProbabilityMeasure m := hc.1 x
  let f (y : Plane) : ℝ := ⟪y - x, z⟫
  have hsq (y : Plane) : f y ^ 2 ≤ ‖z‖ ^ 2 * ‖y - x‖ ^ 2 := by
    have hu := pow_le_pow_left₀ (norm_nonneg (f y)) (norm_inner_le_norm (𝕜 := ℝ) (y - x) z) 2
    simpa only [Real.norm_eq_abs, sq_abs, mul_pow, mul_comm] using hu
  have hi := (hc.2.2.2.2.2.2.1 x).1
  have hfi : Integrable (fun y => f y ^ 2) m :=
    (hi.const_mul (‖z‖ ^ 2)).mono' (by dsimp only [f]; fun_prop)
      (ae_of_all _ fun y => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hsq y)
  have hm : MemLp f 2 m := (memLp_two_iff_integrable_sq (by dsimp only [f]; fun_prop)).2 hfi
  have hle := (integral_sq_le hm).trans
    (integral_mono hfi (hi.const_mul (‖z‖ ^ 2)) hsq)
  rw [integral_const_mul] at hle
  have hf : (fderiv ℝ (smoothedHeight b h) x z) ^ 2 ≤
      (‖z‖ ^ 2 / b ^ 2) * ∫ y, ‖y - x‖ ^ 2 ∂m := by
    rw [hc.2.2.2.2.2.1 x z, mul_pow, inv_pow, div_eq_mul_inv]
    exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq (by ring)
  refine (ENNReal.ofReal_le_ofReal hf).trans_eq ?_
  rw [ENNReal.ofReal_mul (by positivity),
    ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _)]
  rfl

private noncomputable def unitSegment : Measure ℝ := volume.restrict (Ioc 0 1)

private instance : IsProbabilityMeasure unitSegment where
  measure_univ := by norm_num [unitSegment, Real.volume_Ioc]

private theorem smooth_increment (b : ℝ) (hb : 0 < b) (h : Height)
    (hh : ∃ C : ℝ, ∀ x, |h x| ≤ C) (z : Plane) :
    ENNReal.ofReal ((smoothedHeight b h z - smoothedHeight b h 0) ^ 2) ≤
      ∫⁻ s, ENNReal.ofReal (‖z‖ ^ 2 / b ^ 2) * liftedSecondMoment b (s • z) h ∂unitSegment := by
  let f : Plane → ℝ := smoothedHeight b h
  let g (s : ℝ) := fderiv ℝ f (s • z) z
  have hc : ContDiff ℝ (⊤ : ℕ∞) f := (smoothedHeightCalculus h hh b hb).2.1
  have hs : Continuous (fun s : ℝ => s • z) := continuous_id.smul continuous_const
  have hg : Continuous g := ((hc.continuous_fderiv (by simp)).comp hs).clm_apply continuous_const
  have hgi : Integrable g unitSegment := hg.integrableOn_Ioc
  have hg₂ : Integrable (fun s => g s ^ 2) unitSegment := (hg.pow 2).integrableOn_Ioc
  have hderiv (s : ℝ) : HasDerivAt (fun u : ℝ => f (u • z)) (g s) s :=
    ((hc.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_id s).smul_const z)).congr_deriv (by simp [g])
  have he : (∫ s, g s ∂unitSegment) = f z - f 0 := by
    rw [unitSegment, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hderiv s)
        (hg.intervalIntegrable _ _), one_smul, zero_smul]
  have hle := integral_sq_le ((memLp_two_iff_integrable_sq hg.aestronglyMeasurable).2 hg₂)
  rw [he] at hle
  refine (ENNReal.ofReal_le_ofReal hle).trans ?_
  rw [ofReal_integral_eq_lintegral_ofReal hg₂ (ae_of_all _ fun _ => sq_nonneg _)]
  exact lintegral_mono fun s => directional_sq hb h hh (s • z) z

private theorem moment_center {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    {h : Height} (hh : IsPeriodic l h) {b : ℝ} (hb : 0 < b) (x : Plane) :
    liftedSecondMoment b x (center l h) = liftedSecondMoment b x h := by
  obtain ⟨C, hC⟩ := (heightBasics l hl hlt).2.2.2.2.1 h hh |>.1
  have hp := HeightHeat.average_pos hb h.continuous.measurable
    (fun z => (le_abs_self (h z)).trans (hC z)) x
  let c := cellMean l h
  have hs : smoothedHeight b (center l h) x = smoothedHeight b h x - c := by
    change Real.log (∫ y, heatKernel b (x - y) * Real.exp (h y - c)) = _
    simp_rw [sub_eq_add_neg, Real.exp_add, ← mul_assoc, integral_mul_const]
    have hh' : 0 < ∫ y, heatKernel b (x + -y) * Real.exp (h y) := hp
    rw [Real.log_mul hh'.ne' (Real.exp_ne_zero _), Real.log_exp]
    rfl

  unfold liftedSecondMoment maximiser
  congr 1
  congr 1
  ext y
  rw [hs, show center l h y = h y - c by rfl, sub_sub_sub_cancel_right]

private theorem future_increment_sq {η : Mollifier} {l : ℝ≥0∞} {d v t b : ℝ}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace l → Ω → ℝ} {μ : Measure Height}
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) (hμ : IsStationaryLaw η d v l μ)
    (ht : 0 < t) (hb : 0 < b) (z : Plane) :
    (∫⁻ q : Height × Ω, ENNReal.ofReal
      ((smoothedHeight b (flow η d v ξ 0 t q.1 q.2) z -
        smoothedHeight b (flow η d v ξ 0 t q.1 q.2) 0) ^ 2) ∂(μ.prod P)) ≤
      ENNReal.ofReal (‖z‖ ^ 2 / b ^ 2) * ∫⁻ h, liftedSecondMoment b 0 h ∂μ := by
  let : IsProbabilityMeasure μ := hμ.1
  have hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  let H (q : Height × Ω) := flow η d v ξ 0 t q.1 q.2
  have hH : Measurable H := StationaryProof.measurable_flow hd hv hdl hξ ht.le
  let ζ (f : NoiseSpace l) (q : Height × Ω) := ξ f q.2
  have hlaw : (μ.prod P).map (center l ∘ H) = μ :=
    hμ.2.2 _ _ ζ (StationaryProof.product_noise hξ μ) Prod.fst measurable_fst
      measurePreserving_fst.map_eq (StationaryProof.product_indep hξ μ _) t ht
  have hper : ∀ᵐ q ∂(μ.prod P), IsPeriodic l (H q) := by
    have hp := (measurePreserving_snd (μ := μ) (ν := P)).quasiMeasurePreserving.ae ((flowBasic η d v l hd hv hdl hlt Ω P ξ hξ 0 t ht.le).2.2.1)
    have hstart := (measurePreserving_fst (μ := μ) (ν := P)).quasiMeasurePreserving.ae hμ.2.1
    filter_upwards [hp, hstart] with q hp hs
    exact (hp q.1 hs.1).1
  let c := ENNReal.ofReal (‖z‖ ^ 2 / b ^ 2)
  let B (q : Height × Ω) (s : ℝ) := c * liftedSecondMoment b (s • z) (H q)
  have hB : Measurable (Function.uncurry B) := by
    exact ((measurable_liftedSecondMoment b).comp
      ((hH.comp measurable_fst).prodMk (measurable_snd.smul_const z))).const_mul c
  calc
    _ ≤ ∫⁻ q, ∫⁻ s, B q s ∂unitSegment ∂(μ.prod P) := by
      apply lintegral_mono_ae
      filter_upwards [hper] with q hq
      exact smooth_increment b hb (H q) ((heightBasics l hl hlt).2.2.2.2.1 _ hq).1 z
    _ = ∫⁻ s, ∫⁻ q, B q s ∂(μ.prod P) ∂unitSegment :=
      lintegral_lintegral_swap hB.aemeasurable
    _ = _ := by
      have he (s : ℝ) : (∫⁻ q, B q s ∂(μ.prod P)) =
          c * ∫⁻ h, liftedSecondMoment b 0 h ∂μ := by
        have hs : Measurable (fun h : Height => (h, s • z)) :=
          measurable_id.prodMk measurable_const
        have hM := (measurable_liftedSecondMoment b).comp hs
        change Measurable (fun h => liftedSecondMoment b (s • z) h) at hM
        unfold B
        have hMH : Measurable (fun q => liftedSecondMoment b (s • z) (H q)) := hM.comp hH
        rw [lintegral_const_mul c hMH]
        congr 1
        calc
          _ = ∫⁻ q, liftedSecondMoment b (s • z) (center l (H q)) ∂(μ.prod P) := by
            apply lintegral_congr_ae
            filter_upwards [hper] with q hq
            exact (moment_center hl hlt hq hb _).symm
          _ = ∫⁻ h, liftedSecondMoment b (s • z) h ∂μ := by
            have hh := lintegral_map (μ := μ.prod P) hM
              ((StationaryProof.measurable_center hl hlt).comp hH)
            rw [hlaw] at hh
            exact hh.symm
          _ = _ := secondMoment_stationary_space hd hv hdl hlt hμ b (s • z)
      simp only [he, lintegral_const, measure_univ, mul_one]
      rfl

public theorem covariance_increment_of_moment {η : Mollifier} {l : ℝ≥0∞}
    {d v t b R : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace l → Ω → ℝ} {μ : Measure Height}
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) (hμ : IsStationaryLaw η d v l μ)
    (ht : 0 < t) (hb : 0 < b) (hR : 0 ≤ R) (z : Plane)
    (hx : MemLp (fun q : Height × Ω => smoothedHeight b (flow η d v ξ 0 t q.1 q.2) 0)
      2 (μ.prod P))
    (hy : MemLp (fun q : Height × Ω => smoothedHeight b (flow η d v ξ 0 t q.1 q.2) z)
      2 (μ.prod P))
    (hm : (∫⁻ h, liftedSecondMoment b 0 h ∂μ) ≤ ENNReal.ofReal R) :
    stationaryMeanCovariance η d v μ P ξ t b 0 0 -
      stationaryMeanCovariance η d v μ P ξ t b 0 z ≤ (‖z‖ ^ 2 / b ^ 2) * R / 2 := by
  let : IsProbabilityMeasure μ := hμ.1
  let X (q : Height × Ω) := smoothedHeight b (flow η d v ξ 0 t q.1 q.2) 0
  let Y (q : Height × Ω) := smoothedHeight b (flow η d v ξ 0 t q.1 q.2) z
  let F (h : Height) := cov[fun ω => X (h, ω), fun ω => X (h, ω); P]
  let G (h : Height) := cov[fun ω => X (h, ω), fun ω => Y (h, ω); P]
  let J (h : Height) := cov[fun ω => Y (h, ω), fun ω => Y (h, ω); P]
  have hf : Integrable F μ := (KPZ.frozen_covariance_pair hx hx).1
  have hg : Integrable G μ := (KPZ.frozen_covariance_pair hx hy).1
  have hj : Integrable J μ := (KPZ.frozen_covariance_pair hy hy).1
  have hvb : (∫ h, F h + J h - 2 * G h ∂μ) ≤ ∫ q, (Y q - X q) ^ 2 ∂(μ.prod P) := by
    have hi : Integrable (fun q => (Y q - X q) ^ 2) (μ.prod P) :=
      (memLp_two_iff_integrable_sq (hy.sub hx).aestronglyMeasurable).1 (hy.sub hx)
    rw [integral_prod _ hi]
    refine integral_mono_ae ((hf.add hj).sub (hg.const_mul 2)) hi.integral_prod_left ?_
    filter_upwards [KPZ.memLp_two_fiber hx, KPZ.memLp_two_fiber hy] with h hh hk
    have hvar := variance_le_expectation_sq (hk.sub hh).aestronglyMeasurable
    rw [← covariance_self (hk.sub hh).aemeasurable, covariance_sub_sub hk hh hk hh, covariance_comm
      (fun ω => Y (h, ω)) (fun ω => X (h, ω))] at hvar
    change J h - G h - G h + F h ≤ ∫ ω, (Y (h, ω) - X (h, ω)) ^ 2 ∂P at hvar
    linarith only [hvar]
  have hi : Integrable (fun q => (Y q - X q) ^ 2) (μ.prod P) :=
    (memLp_two_iff_integrable_sq (hy.sub hx).aestronglyMeasurable).1 (hy.sub hx)
  have hI := (future_increment_sq hd hv hdl hlt hξ hμ ht hb z).trans (mul_le_mul_right (α := ℝ≥0∞) hm _)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _),
    ← ENNReal.ofReal_mul (by positivity)] at hI
  have hbound := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hI
  have hfj : Integrable (fun h => F h + J h) μ := hf.add hj
  rw [integral_sub hfj (hg.const_mul 2), integral_add hf hj, integral_const_mul] at hvb
  have he := stationary_variance_translate hd hv hdl hlt hξ hμ ht.le (b := b) z
  change (∫ h, J h ∂μ) = ∫ h, F h ∂μ at he
  change (∫ h, F h ∂μ) - (∫ h, G h ∂μ) ≤ _
  linarith only [he, hvb, hbound]

end KPZ.Contrast
