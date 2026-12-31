module

public import KPZ.Proofs.DiskProblem.PlanarSolution
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import KPZ.Proofs.Sanity
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Flux and the logarithmic tail

Polar integration identifies the radial flux with the integral of the potential
times the cutoff solution. Outside the support of the potential the flux is
constant, yielding the logarithm in the proof of Proposition 5.4.
-/

open Filter MeasureTheory Metric Set
open scoped ContDiff RealInnerProductSpace Topology

namespace KPZ.DiskProblem

public noncomputable section

/-- The flux of the cutoff solution, before identifying it with the variational coupling. -/
def cutoffFlux (η : Mollifier) (v : ℝ) : ℝ :=
  v * ∫ x : Plane, η.autocorr x * cutoffSolution η v x

theorem cutoffFlux_eq (η : Mollifier) (v : ℝ) :
    cutoffFlux η v = v * ∫ x : Plane, η.autocorr x * cutoffSolution η v x := by rfl

private def source (η : Mollifier) (v : ℝ) (x : Plane) : ℝ :=
  η.autocorr x * cutoffSolution η v x

theorem integrable_cutoffSource (η : Mollifier) {v : ℝ}
    (hv : ‖scaledProfileOperator (potentialProfile η) v‖ < 1) :
    Integrable (fun x => η.autocorr x * cutoffSolution η v x) := by
  apply ((contDiff_diskAutocorr η).continuous.mul
    (contDiff_cutoffSolution η hv).continuous).integrable_of_hasCompactSupport
  refine HasCompactSupport.intro' (isCompact_closedBall (0 : Plane) (1 / 4))
    isClosed_closedBall fun x hx => ?_
  rw [mem_closedBall, dist_zero_right, not_le] at hx
  exact mul_eq_zero_of_left (η.autocorr_eq_zero_of_lt hx) _

private theorem source_radial (η : Mollifier) (v : ℝ) (x y : Plane) (h : ‖x‖ = ‖y‖) :
    source η v x = source η v y := by
  rw [source, source, diskAutocorr_radial η x y h, cutoffSolution_radial η v x y h]

private theorem norm_smul_diskAxis (r : ℝ) :
    ‖r • diskAxis‖ = |r| := by
  rw [norm_smul, norm_diskAxis, mul_one, Real.norm_eq_abs]

private theorem source_axis_zero (η : Mollifier) (v r : ℝ) (hr : 1 / 4 < r) :
    source η v (r • diskAxis) = 0 := by
  rw [source, η.autocorr_eq_zero_of_lt (by rwa [norm_smul_diskAxis, abs_of_pos (by linarith)]),
    zero_mul]

private theorem integral_source_axis (η : Mollifier) (v r : ℝ) (hr : 1 / 4 < r) :
    (∫ x : Plane, source η v x) =
      (2 * Real.pi) * ∫ t in (0 : ℝ)..r, t * source η v (t • diskAxis) := by
  let f (t : ℝ) := source η v (t • diskAxis)
  have he (x : Plane) : source η v x = f ‖x‖ :=
    source_radial η v x _ (by rw [norm_smul_diskAxis, abs_of_nonneg (norm_nonneg x)])
  have hI : (∫ x : Plane, source η v x) = ∫ x : Plane, f ‖x‖ :=
    integral_congr_ae (Eventually.of_forall he)
  rw [hI]
  rw [integral_fun_norm_addHaar (volume : Measure Plane), measureReal_def,
    EuclideanSpace.volume_ball_fin_two]
  have hdim : Module.finrank ℝ Plane = 2 := by simp [Plane]
  norm_num [hdim, nsmul_eq_mul, smul_eq_mul, ENNReal.toReal_ofReal Real.pi_nonneg, ← mul_assoc]
  have hr₀ : 0 ≤ r := by linarith
  rw [intervalIntegral.integral_of_le hr₀]
  have hset : Ioi (0 : ℝ) = Ioc 0 r ∪ Ioi r := by
    ext t
    simp only [mem_Ioi, mem_union, mem_Ioc]
    constructor
    · intro ht
      rcases le_or_gt t r with h | h
      · exact Or.inl ⟨ht, h⟩
      · exact Or.inr h
    · rintro (⟨ht, _⟩ | ht)
      · exact ht
      · exact hr₀.trans_lt ht
  rw [hset]
  exact integral_union_eq_left_of_forall measurableSet_Ioi fun t ht =>
    mul_eq_zero_of_right _ (source_axis_zero η v t (hr.trans ht))

private theorem segmentAverage_source_eq (η : Mollifier) (v r : ℝ) (hr : 1 / 4 < r) :
    r ^ 2 * segmentAverage (source η v) (r • diskAxis) =
      (∫ x : Plane, source η v x) / (2 * Real.pi) := by
  rw [integral_source_axis η v r hr, mul_div_cancel_left₀ _
    (mul_ne_zero two_ne_zero Real.pi_ne_zero)]
  calc
    r ^ 2 * segmentAverage (source η v) (r • diskAxis) =
        r * ∫ t in (0 : ℝ)..1, (r * t) * source η v ((r * t) • diskAxis) := by
      rw [segmentAverage_apply]
      simp_rw [smul_eq_mul, ← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro t _
      simp only [smul_smul]
      ring_nf
    _ = _ := by
      simpa only [smul_eq_mul, mul_zero, mul_one] using
        intervalIntegral.smul_integral_comp_mul_left
          (f := fun s : ℝ => s * source η v (s • diskAxis)) (a := 0) (b := 1) r

private theorem hasDerivAt_cutoffSolution_axis (η : Mollifier) {v : ℝ}
    (hv : ‖scaledProfileOperator (potentialProfile η) v‖ < 1) {r : ℝ} (hr : 1 / 4 < r) :
    HasDerivAt (fun t : ℝ => cutoffSolution η v (t • diskAxis))
      (-(cutoffFlux η v / (2 * Real.pi) / r)) r := by
  have hh : HasDerivAt (fun t : ℝ => t • diskAxis) diskAxis r := by
    simpa only [id_eq, one_smul] using (hasDerivAt_id r).smul_const diskAxis
  have hg : HasGradientAt (cutoffSolution η v)
      ((-(v * segmentAverage (source η v) (r • diskAxis))) • (r • diskAxis))
      (r • diskAxis) := by
    change HasGradientAt (cutoffSolution η v)
      (((fun x : Plane => (-(v * segmentAverage
        (fun y => η.autocorr y * cutoffSolution η v y) x)) • x)) (r • diskAxis))
      (r • diskAxis)
    rw [← gradient_cutoffSolution η hv]
    exact ((contDiff_cutoffSolution η hv).differentiable (by simp))
      |>.differentiableAt.hasGradientAt
  have h := hg.hasFDerivAt.comp_hasDerivAt r hh
  have hinner : ⟪diskAxis, diskAxis⟫ = 1 := by rw [real_inner_self_eq_norm_sq, norm_diskAxis, one_pow]
  have hfactor := segmentAverage_source_eq η v r hr
  have hr₀ : r ≠ 0 := by linarith
  have he : -(v * segmentAverage (source η v) (r • diskAxis)) * r =
      -(cutoffFlux η v / (2 * Real.pi) / r) := by
    rw [cutoffFlux_eq]
    change -(v * segmentAverage (source η v) (r • diskAxis)) * r =
      -(v * (∫ x, source η v x) / (2 * Real.pi) / r)
    rw [mul_div_assoc, ← hfactor, pow_two]
    field_simp
  simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply, inner_smul_left,
    starRingEnd_apply, star_trivial, hinner, mul_one, he] using h

/-- The weighted size of the gradient in the logarithmic region is the flux per angle. -/
theorem norm_mul_gradient_cutoffSolution (η : Mollifier) {v : ℝ}
    (hv : ‖scaledProfileOperator (potentialProfile η) v‖ < 1) (x : Plane)
    (hx : 1 / 4 < ‖x‖) :
    ‖x‖ * ‖gradient (cutoffSolution η v) x‖ = ‖cutoffFlux η v‖ / (2 * Real.pi) := by
  let r := ‖x‖
  have hrad : segmentAverage (source η v) x = segmentAverage (source η v) (r • diskAxis) := by
    rw [segmentAverage_apply, segmentAverage_apply]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    rw [source_radial η v (t • x) (t • (r • diskAxis)) (by
      rw [norm_smul, norm_smul, norm_smul_diskAxis, abs_of_nonneg (norm_nonneg x)])]
  have hr : r ^ 2 * segmentAverage (source η v) x = (∫ y : Plane, source η v y) / (2 * Real.pi) :=
    hrad ▸ segmentAverage_source_eq η v r hx
  rw [gradient_cutoffSolution η hv]
  change r * ‖(-(v * segmentAverage (source η v) x)) • x‖ = _
  rw [norm_smul, norm_neg]
  change r * (‖v * segmentAverage (source η v) x‖ * r) = _
  have hn : ‖r‖ = r := Real.norm_of_nonneg (norm_nonneg x)
  rw [← hn, ← norm_mul, ← norm_mul]
  have he : r * (v * segmentAverage (source η v) x * r) = cutoffFlux η v / (2 * Real.pi) := by
    rw [show r * (v * segmentAverage (source η v) x * r) =
      v * (r ^ 2 * segmentAverage (source η v) x) by ring, hr]
    exact (mul_div_assoc _ _ _).symm
  rw [he, norm_div, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]

/-- The outer solution is the same logarithm throughout the region of zero potential. -/
theorem cutoffSolution_log (η : Mollifier) {v : ℝ}
    (hv : ‖scaledProfileOperator (potentialProfile η) v‖ < 1) (x : Plane)
    (hx : 1 / 4 < ‖x‖) :
    cutoffSolution η v x = 1 - cutoffFlux η v / (2 * Real.pi) * Real.log ‖x‖ := by
  let f (r : ℝ) := cutoffSolution η v (r • diskAxis)
  let g (r : ℝ) := 1 - cutoffFlux η v / (2 * Real.pi) * Real.log r
  have hf (r : ℝ) (hr : r ∈ Ioi (1 / 4 : ℝ)) :
      HasDerivAt f (-(cutoffFlux η v / (2 * Real.pi) / r)) r :=
    hasDerivAt_cutoffSolution_axis η hv hr
  have hg (r : ℝ) (hr : r ∈ Ioi (1 / 4 : ℝ)) :
      HasDerivAt g (-(cutoffFlux η v / (2 * Real.pi) / r)) r := by
    have hr₀ : r ≠ 0 := by have := mem_Ioi.mp hr; linarith
    dsimp only [g]
    simpa only [zero_sub, div_eq_mul_inv, Pi.sub_def] using
      (hasDerivAt_const r (1 : ℝ)).sub ((Real.hasDerivAt_log hr₀).const_mul
        (cutoffFlux η v / (2 * Real.pi)))
  have hone : (1 : ℝ) ∈ Ioi (1 / 4) := by norm_num
  have hfg : f 1 = g 1 := by
    simp only [g, Real.log_one, mul_zero, sub_zero, f, one_smul,
      cutoffSolution_boundary η v diskAxis norm_diskAxis]
  have he := isOpen_Ioi.eqOn_of_deriv_eq (convex_Ioi _).isPreconnected
    (fun r hr => (hf r hr).differentiableAt.differentiableWithinAt)
    (fun r hr => (hg r hr).differentiableAt.differentiableWithinAt)
    (fun r hr => (hf r hr).deriv.trans (hg r hr).deriv.symm) hone hfg
  exact (cutoffSolution_radial η v x (‖x‖ • diskAxis)
    (by rw [norm_smul_diskAxis, abs_of_nonneg (norm_nonneg x)])).trans (he hx)

private def profileMoment (g : Profile) : ℝ :=
  ∫ t in (0 : ℝ)..1, t * g (projIcc 0 1 zero_le_one t)

private theorem continuous_profileMomentIntegrand (g : Profile) :
    Continuous (fun t : ℝ => t * g (projIcc 0 1 zero_le_one t)) :=
  continuous_id.mul (g.continuous.comp continuous_projIcc)

private def profileMomentLinear : Profile →ₗ[ℝ] ℝ where
  toFun := profileMoment
  map_add' g h := by
    simpa only [profileMoment, ContinuousMap.add_apply, mul_add] using
      intervalIntegral.integral_add ((continuous_profileMomentIntegrand g).intervalIntegrable 0 1)
        ((continuous_profileMomentIntegrand h).intervalIntegrable 0 1)
  map_smul' c g := by
    simp only [profileMoment, ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply]
    simp_rw [mul_left_comm _ c, intervalIntegral.integral_const_mul]

private def profileMomentCLM : Profile →L[ℝ] ℝ :=
  profileMomentLinear.mkContinuous 1 fun g => by
    rw [one_mul]
    change ‖profileMoment g‖ ≤ ‖g‖
    unfold profileMoment
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ‖g‖) ?_).trans_eq ?_
    · intro t ht
      rw [Set.uIoc_of_le zero_le_one] at ht
      rw [norm_mul, Real.norm_of_nonneg ht.1.le, ← one_mul ‖g‖]
      exact mul_le_mul ht.2 (g.norm_coe_le_norm _) (norm_nonneg _) zero_le_one
    · norm_num

private theorem cutoffFlux_eq_moment (η : Mollifier) {v : ℝ}
    (hv : ‖scaledProfileOperator (potentialProfile η) v‖ < 1) :
    cutoffFlux η v = (2 * Real.pi) * v *
      profileMomentCLM (potentialProfile η * neumannProfile (potentialProfile η) v) := by
  rw [cutoffFlux_eq]
  change v * (∫ x, source η v x) = _
  rw [integral_source_axis η v 1 (by norm_num)]
  rw [← mul_assoc, mul_comm v (2 * Real.pi)]
  congr 1
  unfold profileMomentCLM
  change (∫ t in (0 : ℝ)..1, t * source η v (t • diskAxis)) = profileMoment _
  unfold profileMoment
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  have hn : ‖t • diskAxis‖ = t := (norm_smul_diskAxis t).trans (abs_of_nonneg ht.1)
  have hnorm : ‖t • diskAxis‖ ≤ 1 := hn.trans_le ht.2
  dsimp only
  rw [source, projIcc_of_mem _ ht, ContinuousMap.mul_apply, potentialProfile_apply,
    cutoffSolution_eq_neumannProfile η hv _ hnorm]
  congr 3
  exact Subtype.ext hn

/-- The flux depends analytically on the coupling in the convergence region. -/
theorem analyticAt_cutoffFlux (η : Mollifier) {v : ℝ}
    (hv : ‖v‖ * ‖potentialProfile η‖ < 1) :
    AnalyticAt ℝ (cutoffFlux η) v := by
  let ρ := potentialProfile η
  have ht := (norm_scaledProfileOperator_le ρ v).trans_lt hv
  have hm : AnalyticAt ℝ (fun t => ρ * neumannProfile ρ t) v :=
    analyticAt_const.mul (analyticAt_neumannProfile ρ ht)
  have hM : AnalyticAt ℝ (fun t => profileMomentCLM (ρ * neumannProfile ρ t)) v :=
    (profileMomentCLM.analyticAt _).comp (f := fun t => ρ * neumannProfile ρ t) hm
  have ha : AnalyticAt ℝ (fun t => (2 * Real.pi) * t *
      profileMomentCLM (ρ * neumannProfile ρ t)) v :=
    (analyticAt_const.mul analyticAt_id).mul hM
  apply ha.congr
  have hc : Continuous (fun t : ℝ => ‖t‖ * ‖ρ‖) := continuous_norm.mul continuous_const
  filter_upwards [hc.continuousAt.eventually_lt continuousAt_const hv] with t ht
  exact (cutoffFlux_eq_moment η ((norm_scaledProfileOperator_le ρ t).trans_lt ht)).symm

end

end KPZ.DiskProblem
