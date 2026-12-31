module

public import KPZ.Statements.Sec05.HelfferSjostrand
import KPZ.Proofs.Sec05.HelfferSjostrand.Periodic
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Calculus
import KPZ.Proofs.Common.Moments
import KPZ.Proofs.Sec05.Trial.Signed
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Differentiating the smoothed height

The maximiser `m_s^x(H)` of (2.3) represents the derivative of `F_s(·, x)` at `H` on `C(𝕋_l)`.
Estimates uniform in `x` also give differentiability of the spatial average in (2.9).
-/

open Filter MeasureTheory Asymptotics
open scoped ENNReal BoundedContinuousFunction Topology

namespace KPZ.HelfferSjostrand.Measurements

open Foundations.HeightHeat

local notation "Profile" => (Plane →ᵇ ℝ)

private theorem bounded (g : Profile) : ∃ C : ℝ, ∀ y, |g y| ≤ C :=
  ⟨‖g‖, fun y => g.norm_coe_le_norm y⟩

private theorem probability {s : ℝ} (hs : 0 < s) (g : Profile) (x : Plane) :
    IsProbabilityMeasure (maximiser s g x) :=
  (Foundations.smoothedHeightCalculus g.toContinuousMap (bounded g) s hs).1 x

private theorem smoothing_lipschitz {s : ℝ} (hs : 0 < s) (g k : Profile) (x : Plane) :
    |smoothedHeight s g x - smoothedHeight s k x| ≤ ‖g - k‖ := by
  apply abs_le.mpr
  constructor
  · have h := (Foundations.smoothedHeightCalculus g.toContinuousMap (bounded g) s hs).2.2.2.2.2.2.2
      k.toContinuousMap (bounded k) ‖g - k‖ (fun y => by
        have h := (g - k).norm_coe_le_norm y
        change |g y - k y| ≤ ‖g - k‖ at h
        change k y ≤ g y + ‖g - k‖
        linarith only [(abs_le.mp h).1]) x
    change smoothedHeight s k x ≤ smoothedHeight s g x + ‖g - k‖ at h
    linarith only [h]
  · have h := (Foundations.smoothedHeightCalculus k.toContinuousMap (bounded k) s hs).2.2.2.2.2.2.2
      g.toContinuousMap (bounded g) ‖g - k‖ (fun y => by
        have h := (g - k).norm_coe_le_norm y
        change |g y - k y| ≤ ‖g - k‖ at h
        change g y ≤ k y + ‖g - k‖
        linarith only [(abs_le.mp h).2]) x
    change smoothedHeight s g x ≤ smoothedHeight s k x + ‖g - k‖ at h
    linarith only [h]

private theorem tilt_integral {s : ℝ} (hs : 0 < s) (g k : Profile) (x : Plane) (f : Plane → ℝ) :
    (∫ y, f y ∂maximiser s g x) =
      ∫ y, f y * Real.exp (g y - k y - (smoothedHeight s g x - smoothedHeight s k x))
        ∂maximiser s k x := by
  have hd (h : Profile) : Measurable (fun y => ENNReal.ofReal
      (heatKernel s (x - y) * Real.exp (h y - smoothedHeight s h x))) := by
    unfold heatKernel
    fun_prop
  unfold maximiser
  rw [integral_withDensity_eq_integral_toReal_smul (hd g)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul (hd k)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  refine ae_of_all _ fun y => ?_
  simp only [ENNReal.toReal_ofReal (mul_nonneg (kernel_pos hs _).le (Real.exp_pos _).le),
    smul_eq_mul]
  have he : Real.exp (g y - smoothedHeight s g x) =
      Real.exp (k y - smoothedHeight s k x) *
        Real.exp (g y - k y - (smoothedHeight s g x - smoothedHeight s k x)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he]
  ring

private theorem mean_exp {s : ℝ} (hs : 0 < s) (g a : Profile) (x : Plane) :
    (∫ y, Real.exp (a y) ∂maximiser s g x) =
      Real.exp (smoothedHeight s (g + a : Profile) x - smoothedHeight s g x) := by
  have := probability hs (g + a) x
  have h := tilt_integral hs (g + a) g x (fun _ => 1)
  have he (y : Plane) :
      Real.exp ((g + a : Profile) y - g y -
        (smoothedHeight s (g + a : Profile) x - smoothedHeight s g x)) =
      Real.exp (a y) *
        Real.exp (-(smoothedHeight s (g + a : Profile) x - smoothedHeight s g x)) := by
    rw [← Real.exp_add]
    congr 1
    change g y + a y - g y - _ = _
    ring
  simp only [integral_const, probReal_univ, one_smul, one_mul, he, integral_mul_const,
    Real.exp_neg] at h
  simpa only [one_mul] using (mul_inv_eq_iff_eq_mul₀ (Real.exp_pos _).ne').mp h.symm

private theorem log_remainder {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.log (1 + u) - u| ≤ 2 * |u| ^ 2 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := -u) (by rw [abs_neg]; linarith only [hu]) 1
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_add, pow_one, div_one, abs_neg,
    sub_neg_eq_add, add_comm (-u), ← sub_eq_add_neg, Nat.reduceAdd] at h
  refine h.trans ((div_le_iff₀ (by linarith)).2 ?_)
  nlinarith [mul_nonneg (sq_nonneg |u|) (show 0 ≤ 1 - 2 * |u| by linarith)]

private theorem smoothing_remainder {s : ℝ} (hs : 0 < s) (g a : Profile) (x : Plane)
    (ha : ‖a‖ ≤ 1 / 4) :
    |smoothedHeight s (g + a : Profile) x - smoothedHeight s g x -
      ∫ y, a y ∂maximiser s g x| ≤ 9 * ‖a‖ ^ 2 := by
  let μ := maximiser s g x
  have : IsProbabilityMeasure μ := probability hs g x
  let u := ∫ y, (Real.exp (a y) - 1) ∂μ
  have hi : Integrable (fun y => Real.exp (a y)) μ :=
    Trial.integrable_bounded (a.continuous.measurable.exp) (B := Real.exp ‖a‖)
      (fun y => by
        rw [abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr ((le_abs_self _).trans (a.norm_coe_le_norm y)))
  have ha' (y : Plane) : |a y| ≤ ‖a‖ := a.norm_coe_le_norm y
  have hai : Integrable (fun y => a y) μ := Trial.integrable_bounded a.continuous.measurable ha'
  have hu : |u| ≤ 2 * ‖a‖ := abs_integral_le_const fun y =>
    (Real.abs_exp_sub_one_le ((ha' y).trans (by linarith))).trans
      (mul_le_mul_of_nonneg_left (ha' y) (by norm_num))
  have hr : |u - ∫ y, a y ∂μ| ≤ ‖a‖ ^ 2 := by
    dsimp only [u]
    have hi' : Integrable (fun y => Real.exp (a y) - 1) μ := hi.sub (integrable_const 1)
    rw [← integral_sub hi' hai]
    exact abs_integral_le_const fun y =>
      (Real.abs_exp_sub_one_sub_id_le ((ha' y).trans (by linarith))).trans
        (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (ha' y) _)
  have hlog : Real.log (1 + u) = smoothedHeight s (g + a : Profile) x - smoothedHeight s g x := by
    dsimp only [u, μ]
    rw [integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul,
      add_sub_cancel, mean_exp hs, Real.log_exp]
  rw [← hlog]
  calc
    _ ≤ |Real.log (1 + u) - u| + |u - ∫ y, a y ∂μ| := by
      convert abs_add_le (Real.log (1 + u) - u) (u - ∫ y, a y ∂μ) using 2
      ring
    _ ≤ 2 * |u| ^ 2 + ‖a‖ ^ 2 :=
      add_le_add (log_remainder (hu.trans (by linarith))) hr
    _ ≤ _ := by
      nlinarith [pow_le_pow_left₀ (abs_nonneg u) hu 2]

private theorem mean_difference {s : ℝ} (hs : 0 < s) (g k a : Profile) (x : Plane)
    (hgk : ‖g - k‖ ≤ 1 / 2) :
    |(∫ y, a y ∂maximiser s g x) - ∫ y, a y ∂maximiser s k x| ≤
      (4 * ‖g - k‖) * ‖a‖ := by
  let μ := maximiser s k x
  have : IsProbabilityMeasure μ := probability hs k x
  let b (y : Plane) := g y - k y - (smoothedHeight s g x - smoothedHeight s k x)
  have hb (y : Plane) : |b y| ≤ 2 * ‖g - k‖ :=
    (abs_sub _ _).trans (by
      have h := (g - k).norm_coe_le_norm y
      change |g y - k y| ≤ ‖g - k‖ at h
      linarith [smoothing_lipschitz hs g k x])
  have hm : Measurable b := (g.continuous.measurable.sub k.continuous.measurable).sub_const _
  have hi : Integrable (fun y => a y * Real.exp (b y)) μ :=
    Trial.integrable_bounded (a.continuous.measurable.mul hm.exp)
      (B := ‖a‖ * Real.exp (2 * ‖g - k‖))
      (fun y => by
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul (a.norm_coe_le_norm y)
          (Real.exp_le_exp.mpr ((le_abs_self _).trans (hb y))) (Real.exp_pos _).le (norm_nonneg _))
  rw [tilt_integral hs g k x (fun y => a y)]
  change |(∫ y, a y * Real.exp (b y) ∂μ) - ∫ y, a y ∂μ| ≤ _
  rw [← integral_sub hi (Trial.integrable_bounded a.continuous.measurable a.norm_coe_le_norm)]
  apply abs_integral_le_const
  intro y
  rw [← mul_sub_one, abs_mul, mul_comm (4 * ‖g - k‖)]
  exact mul_le_mul (a.norm_coe_le_norm y)
    ((Real.abs_exp_sub_one_le ((hb y).trans (by linarith))).trans (by linarith [hb y]))
    (abs_nonneg _) (norm_nonneg _)

variable {l : ℝ≥0∞}

private theorem measurable_mean {s : ℝ} (hs : 0 < s) (g a : PeriodicHeight l) :
    Measurable (fun x => ∫ y, a.1 y ∂maximiser s g.1 x) := by
  have hp (x : Plane) : 0 < heatAverage s (fun y => Real.exp (g.1 y)) x :=
    average_pos hs g.1.continuous.measurable
      (fun y => (le_abs_self _).trans (PeriodicHeight.abs_apply_le_norm g y)) x
  simp_rw [maximiser_integral_eq hs g.1.continuous.measurable _ (hp _) (fun y => a.1 y)]
  exact (measurable_heatAverage s (a.1.continuous.measurable.mul
    g.1.continuous.measurable.exp)).div (measurable_heatAverage s g.1.continuous.measurable.exp)

private theorem norm_mean_le {s : ℝ} (hs : 0 < s) (g a : PeriodicHeight l) (x : Plane) :
    |∫ y, a.1 y ∂maximiser s g.1 x| ≤ ‖a‖ := by
  have := probability hs g.1 x
  exact abs_integral_le_const (PeriodicHeight.abs_apply_le_norm a)

private theorem integrable_mean {s : ℝ} (hs : 0 < s) (ν : Measure Plane) [IsFiniteMeasure ν]
    (g a : PeriodicHeight l) :
    Integrable (fun x => ∫ y, a.1 y ∂maximiser s g.1 x) ν :=
  Trial.integrable_bounded (measurable_mean hs g a) (norm_mean_le hs g a)

private noncomputable def averageDerivative {s : ℝ} (hs : 0 < s)
    (ν : Measure Plane) [IsProbabilityMeasure ν] (g : PeriodicHeight l) :
    PeriodicHeight l →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun a => ∫ x, ∫ y, a.1 y ∂maximiser s g.1 x ∂ν
      map_add' := fun a b => by
        have he (x : Plane) :
            (∫ y, (a + b).1 y ∂maximiser s g.1 x) =
              (∫ y, a.1 y ∂maximiser s g.1 x) + ∫ y, b.1 y ∂maximiser s g.1 x := by
          have := probability hs g.1 x
          simpa only [PeriodicHeight.integralCLM_apply] using
            (PeriodicHeight.integralCLM (maximiser s g.1 x)).map_add a b
        simp_rw [he]
        exact integral_add (integrable_mean hs ν g a) (integrable_mean hs ν g b)
      map_smul' := fun c a => by
        change (∫ x, ∫ y, c * a.1 y ∂maximiser s g.1 x ∂ν) =
          c * ∫ x, ∫ y, a.1 y ∂maximiser s g.1 x ∂ν
        simp_rw [integral_const_mul] }
    1 (fun a => by
      change ‖∫ x, ∫ y, a.1 y ∂maximiser s g.1 x ∂ν‖ ≤ 1 * ‖a‖
      simpa only [one_mul, Real.norm_eq_abs] using abs_integral_le_const (m := ν)
        (norm_mean_le hs g a))

private theorem averageDerivative_apply {s : ℝ} (hs : 0 < s) (ν : Measure Plane)
    [IsProbabilityMeasure ν] (g a : PeriodicHeight l) :
    averageDerivative hs ν g a = ∫ x, ∫ y, a.1 y ∂maximiser s g.1 x ∂ν := rfl

private theorem averageDerivative_continuous {s : ℝ} (hs : 0 < s) (ν : Measure Plane)
    [IsProbabilityMeasure ν] :
    Continuous (averageDerivative hs ν : PeriodicHeight l → _) := by
  rw [continuous_iff_continuousAt]
  intro k
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨min (1 / 2) (ε / 4), lt_min (by norm_num) (by positivity), ?_⟩
  intro g hg
  rw [dist_eq_norm] at hg ⊢
  refine lt_of_le_of_lt ?_
    (show 4 * ‖g - k‖ < ε by linarith only [lt_of_lt_of_le hg (min_le_right _ _)])
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro a
  change ‖averageDerivative hs ν g a - averageDerivative hs ν k a‖ ≤ _
  rw [Real.norm_eq_abs, averageDerivative_apply, averageDerivative_apply,
    ← integral_sub (integrable_mean hs ν g a) (integrable_mean hs ν k a)]
  exact abs_integral_le_const fun x => mean_difference hs g.1 k.1 a.1 x
    (le_of_lt (hg.trans_le (min_le_left _ _)))

private theorem smooth_integrable (hl : 0 < l) (hlt : l < ⊤) {s : ℝ} (hs : 0 < s)
    (ν : Measure Plane) [IsFiniteMeasure ν] (g : PeriodicHeight l) :
    Integrable (smoothedHeight s g.1) ν := by
  have hc := Foundations.smoothedHeightCalculus g.1.toContinuousMap (bounded g.1) s hs
  let h : Height := ⟨smoothedHeight s g.1, hc.2.1.continuous⟩
  obtain ⟨C, hC⟩ := Foundations.Tools.bounded_of_periodic hl hlt
    (h := h) (hc.2.2.1 l g.isPeriodic)
  exact Trial.integrable_bounded hc.2.1.continuous.measurable hC

private theorem average_hasFDerivAt (hl : 0 < l) (hlt : l < ⊤) {s : ℝ} (hs : 0 < s)
    (ν : Measure Plane) [IsProbabilityMeasure ν] (g : PeriodicHeight l) :
    HasFDerivAt (fun k : PeriodicHeight l => ∫ x, smoothedHeight s k.1 x ∂ν)
      (averageDerivative hs ν g) g := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, isLittleO_iff]
  intro ε hε
  filter_upwards [Metric.ball_mem_nhds (0 : PeriodicHeight l)
    (lt_min (show (0 : ℝ) < 1 / 4 by norm_num) (show 0 < ε / 9 by positivity))]
    with a ha
  rw [Metric.mem_ball, dist_zero_right, lt_min_iff] at ha
  have hi : Integrable (fun x => smoothedHeight s (g + a).1 x - smoothedHeight s g.1 x) ν :=
    (smooth_integrable hl hlt hs ν (g + a)).sub (smooth_integrable hl hlt hs ν g)
  rw [averageDerivative_apply, Real.norm_eq_abs,
    ← integral_sub (smooth_integrable hl hlt hs ν (g + a)) (smooth_integrable hl hlt hs ν g),
    ← integral_sub hi (integrable_mean hs ν g a)]
  refine (abs_integral_le_const fun x => smoothing_remainder hs g.1 a.1 x ha.1.le).trans ?_
  calc
    9 * ‖a‖ ^ 2 = (9 * ‖a‖) * ‖a‖ := by ring
    _ ≤ ε * ‖a‖ := mul_le_mul_of_nonneg_right (by linarith only [ha.2]) (norm_nonneg _)

private theorem average_smooth (hl : 0 < l) (hlt : l < ⊤) {s : ℝ} (hs : 0 < s)
    (ν : Measure Plane) [IsProbabilityMeasure ν] :
    ContDiff ℝ 1 (fun g : PeriodicHeight l => ∫ x, smoothedHeight s g.1 x ∂ν) ∧
      LipschitzWith 1 (fun g : PeriodicHeight l => ∫ x, smoothedHeight s g.1 x ∂ν) := by
  refine ⟨contDiff_one_iff_hasFDerivAt.mpr ⟨_, averageDerivative_continuous hs ν,
    average_hasFDerivAt hl hlt hs ν⟩, ?_⟩
  rw [lipschitzWith_iff_dist_le_mul]
  intro g k
  rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul,
    ← integral_sub (smooth_integrable hl hlt hs ν g) (smooth_integrable hl hlt hs ν k)]
  exact abs_integral_le_const (smoothing_lipschitz hs g.1 k.1)

private noncomputable def cellLaw (l : ℝ≥0∞) : Measure Plane :=
  (l ^ 2)⁻¹ • (volume.restrict (cell l))

private theorem cellLaw_probability (hl : 0 < l) (hlt : l < ⊤) :
    IsProbabilityMeasure (cellLaw l) := by
  have hvol : volume (cell l) = l ^ 2 := by
    rw [Foundations.Tools.volume_cell_eq hl hlt,
      ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hlt.ne]
  exact ⟨by
    simp only [cellLaw, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul, hvol]
    exact ENNReal.inv_mul_cancel (pow_ne_zero _ hl.ne') (ENNReal.pow_ne_top hlt.ne)⟩

/-- For `s > 0` the spatial average `⟨F_s(H, ·)⟩`, used in (2.9) with `s = 1`, is continuously
differentiable and 1-Lipschitz on `C(𝕋_l)`. -/
public theorem cellMeanSmoothedHeight_smooth (hl : 0 < l) (hlt : l < ⊤) {s : ℝ} (hs : 0 < s) :
    ContDiff ℝ 1 (onTorus l fun h => cellMean l (smoothedHeight s h)) ∧
      LipschitzWith 1 (onTorus l fun h => cellMean l (smoothedHeight s h)) := by
  have := cellLaw_probability hl hlt
  have he (g : PeriodicHeight l) :
      (∫ x, smoothedHeight s g.1 x ∂cellLaw l) =
        onTorus l (fun h => cellMean l (smoothedHeight s h)) g := by
    rw [cellLaw, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_pow, smul_eq_mul]
    rfl
  simpa only [he] using average_smooth hl hlt hs (cellLaw l)

end KPZ.HelfferSjostrand.Measurements

open KPZ.HelfferSjostrand.Measurements in
/-- The derivative of the smoothed height in (2.3) is integration against the maximiser. -/
public theorem KPZ.smoothedHeightDerivative : KPZ.SmoothedHeightDerivative.Stmt := by
  intro l hl hlt x s hs
  have he (g : KPZ.PeriodicHeight l) :
      (∫ y, KPZ.smoothedHeight s g.1 y ∂Measure.dirac x) =
        KPZ.onTorus l (fun h => KPZ.smoothedHeight s h x) g := integral_dirac _ _
  refine ⟨?_, ?_, ?_⟩
  · simpa only [he] using (average_smooth hl hlt hs (Measure.dirac x)).1
  · simpa only [he] using (average_smooth hl hlt hs (Measure.dirac x)).2
  · intro g a
    have h := average_hasFDerivAt hl hlt hs (Measure.dirac x) g
    simp only [he] at h
    rw [h.fderiv, averageDerivative_apply, integral_dirac]
