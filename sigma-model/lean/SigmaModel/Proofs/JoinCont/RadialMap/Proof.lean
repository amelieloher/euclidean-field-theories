module

public import SigmaModel.Statements.JoinCont.Collar
import SigmaModel.Proofs.JoinCont.RadialMap.Ramp
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # `JoinContRadialMap`
referee C2, replacing the collar construction of P2:L4207–4219. The member `φ t` of the family
is the convolution of `ramp s (2 s t)` with a smooth even bump of radius `δ`.
-/

public section

open MeasureTheory Set Filter Topology
open scoped Convolution

namespace SigmaModel

namespace JoinContRadialMap

/-- A smooth even probability density supported in `(-δ, δ)`. -/
private structure Weight (δ : ℝ) (w : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ (⊤ : ℕ∞) w
  compact : HasCompactSupport w
  nonneg : ∀ y, 0 ≤ w y
  total : ∫ y, w y = 1
  even : ∀ y, w (-y) = w y
  small : ∀ y, w y ≠ 0 → |y| < δ
  deriv_zero : ∀ y, y ∉ Icc (-δ) δ → deriv w y = 0

private theorem exists_weight {δ : ℝ} (hδ : 0 < δ) : ∃ w, Weight δ w := by
  let b : ContDiffBump (0 : ℝ) := ⟨δ / 2, δ, by positivity, by linarith⟩
  refine ⟨b.normed volume, b.contDiff_normed, b.hasCompactSupport_normed, b.nonneg_normed,
    b.integral_normed, b.normed_neg, fun y hy => ?_, fun y hy => ?_⟩
  · have h : y ∈ Function.support (b.normed volume) := hy
    rw [b.support_normed_eq, Metric.mem_ball, Real.dist_eq, sub_zero] at h
    exact h
  · refine image_eq_zero_of_notMem_tsupport fun h => hy ?_
    have h' := tsupport_deriv_subset h
    rw [b.tsupport_normed_eq, Real.closedBall_eq_Icc, zero_sub, zero_add] at h'
    exact h'

/-- The smoothing of `g` by the weight `w`. -/
private noncomputable def smooth (w g : ℝ → ℝ) (u : ℝ) : ℝ := ∫ y, w y * g (u - y)

variable {δ : ℝ} {w g h : ℝ → ℝ} {u : ℝ}

private theorem integrable_mul (hw : Weight δ w) (hg : Continuous g) :
    Integrable fun y => w y * g (u - y) :=
  (hw.smooth.continuous.mul (hg.comp (continuous_const.sub continuous_id)))
    |>.integrable_of_hasCompactSupport hw.compact.mul_right

private theorem smooth_mono (hw : Weight δ w) (hg : Continuous g) (hh : Continuous h) {v : ℝ}
    (le : ∀ y, |y| < δ → g (u - y) ≤ h (v - y)) : smooth w g u ≤ smooth w h v := by
  refine integral_mono (integrable_mul hw hg) (integrable_mul hw hh) fun y => ?_
  by_cases hy : w y = 0
  · simp [hy]
  · exact mul_le_mul_of_nonneg_left (le y (hw.small y hy)) (hw.nonneg y)

private theorem smooth_const (hw : Weight δ w) (c : ℝ) : smooth w (fun _ => c) u = c := by
  rw [smooth, integral_mul_const, hw.total, one_mul]

private theorem smooth_sub (hw : Weight δ w) (hg : Continuous g) (hh : Continuous h) (v : ℝ) :
    smooth w g u - smooth w h v = ∫ y, w y * (g (u - y) - h (v - y)) := by
  unfold smooth
  rw [← integral_sub (integrable_mul hw hg) (integrable_mul hw hh)]
  exact integral_congr_ae (Eventually.of_forall fun y => (mul_sub _ _ _).symm)

private theorem abs_smooth_sub (hw : Weight δ w) (hg : Continuous g) (hh : Continuous h)
    {v C : ℝ} (le : ∀ y, |g (u - y) - h (v - y)| ≤ C) :
    |smooth w g u - smooth w h v| ≤ C := by
  have wi : Integrable w := hw.smooth.continuous.integrable_of_hasCompactSupport hw.compact
  rw [smooth_sub hw hg hh, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (wi.mul_const C) (Eventually.of_forall fun y => ?_)).trans
    (le_of_eq (by rw [integral_mul_const, hw.total, one_mul]))
  rw [norm_mul, Real.norm_of_nonneg (hw.nonneg y), Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (le y) (hw.nonneg y)

/-- The first moment of an even weight vanishes. -/
private theorem smooth_id (hw : Weight δ w) (u : ℝ) : smooth w (fun v => v) u = u := by
  have odd : ∫ y, w y * y = 0 := by
    have h := integral_neg_eq_self (fun y => w y * y) volume
    simp only [hw.even, mul_neg, integral_neg] at h
    linarith
  have i1 : Integrable fun y => w y * u :=
    (hw.smooth.continuous.integrable_of_hasCompactSupport hw.compact).mul_const u
  have i2 : Integrable fun y => w y * y :=
    (hw.smooth.continuous.mul continuous_id).integrable_of_hasCompactSupport hw.compact.mul_right
  unfold smooth
  simp only [mul_sub]
  rw [integral_sub i1 i2, odd, integral_mul_const, hw.total, one_mul, sub_zero]

private theorem smooth_neg (hw : Weight δ w) (odd : ∀ v, g (-v) = -g v) (u : ℝ) :
    smooth w g (-u) = -smooth w g u := by
  unfold smooth
  rw [← integral_neg_eq_self (fun y => w y * g (-u - y)) volume, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [hw.even, sub_neg_eq_add]
  rw [show -u + y = -(u - y) by ring, odd, mul_neg]

private theorem contDiff_smooth (hw : Weight δ w) (hg : Continuous g) :
    ContDiff ℝ (⊤ : ℕ∞) (smooth w g) :=
  hw.compact.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) (μ := volume) (n := ⊤)
    hw.smooth hg.locallyIntegrable

/-- The derivative falls on the weight; written as an integral over a fixed compact set. -/
private theorem deriv_smooth (hw : Weight δ w) (hg : Continuous g) (u : ℝ) :
    deriv (smooth w g) u = ∫ y in Icc (-δ) δ, deriv w y * g (u - y) := by
  have d := hw.compact.hasDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
    (μ := volume) (hw.smooth.of_le (WithTop.coe_le_coe.2 le_top)) hg.locallyIntegrable u
  have e : deriv (smooth w g) u = ∫ y, deriv w y * g (u - y) := d.deriv
  rw [e, setIntegral_eq_integral_of_forall_compl_eq_zero]
  intro y hy
  rw [hw.deriv_zero y hy, zero_mul]

/-- The width of the flat part at time `t`, clamped outside `[0, 1]`. -/
private noncomputable def width (s t : ℝ) : ℝ := 2 * s * max 0 (min t 1)

variable {s t : ℝ}

private theorem width_mem (hs : 0 < s) (t : ℝ) : width s t ∈ Icc 0 (2 * s) :=
  ⟨mul_nonneg (by linarith) (le_max_left _ _),
    mul_le_of_le_one_right (by linarith) (max_le zero_le_one (min_le_right _ _))⟩

private theorem width_of_mem (ht : t ∈ Icc (0 : ℝ) 1) : width s t = 2 * s * t := by
  rw [width, min_eq_left ht.2, max_eq_right ht.1]

private theorem continuous_family (hs : 0 < s) :
    Continuous fun p : ℝ × ℝ => ramp s (width s p.1) p.2 :=
  continuous_ramp s hs (by unfold width; fun_prop) fun t => (width_mem hs t).2

private theorem continuous_member (hs : 0 < s) (t : ℝ) : Continuous (ramp s (width s t)) :=
  (lipschitz_ramp hs (width_mem hs t).1 (width_mem hs t).2).continuous

private theorem rampSlope_nonneg (hs : 0 < s) (t : ℝ) : 0 ≤ rampSlope s (width s t) :=
  zero_le_one.trans (one_le_rampSlope hs (width_mem hs t).1 (width_mem hs t).2)

private theorem deriv_bounds (hw : Weight δ w) (hs : 0 < s) (t u : ℝ) :
    0 ≤ deriv (smooth w (ramp s (width s t))) u ∧
      deriv (smooth w (ramp s (width s t))) u ≤ 3 := by
  have gc := continuous_member hs t
  refine ⟨Monotone.deriv_nonneg fun a b hab => ?_, ?_⟩
  · exact smooth_mono hw gc gc fun y _ => monotone_ramp s (rampSlope_nonneg hs t) (by linarith)
  · have lip : LipschitzWith 3 (smooth w (ramp s (width s t))) := by
      refine LipschitzWith.of_dist_le_mul fun a b => ?_
      rw [Real.dist_eq]
      refine abs_smooth_sub hw gc gc fun y => ?_
      have h := (lipschitz_ramp hs (width_mem hs t).1 (width_mem hs t).2).dist_le_mul
        (a - y) (b - y)
      rwa [dist_sub_right, Real.dist_eq] at h
    exact (le_abs_self _).trans (by simpa using norm_deriv_le_of_lipschitz (x₀ := u) lip)

private theorem one_le_deriv (hw : Weight δ w) (hs : 0 < s) (t : ℝ)
    (hu : width s t + δ ≤ |u|) : 1 ≤ deriv (smooth w (ramp s (width s t))) u := by
  set φ := smooth w (ramp s (width s t)) with hφ
  have gc := continuous_member hs t
  have diff : Differentiable ℝ φ := (contDiff_smooth hw gc).differentiable (by norm_num)
  have pos : ∀ x, width s t + δ ≤ x → 1 ≤ deriv φ x := fun x hx => by
    refine ge_of_tendsto ((diff x).hasDerivAt.tendsto_slope.mono_left
      (nhdsWithin_mono x fun z (hz : z ∈ Ioi x) => ne_of_gt hz)) ?_
    filter_upwards [self_mem_nhdsWithin] with z (hz : x < z)
    have inc : φ x + (z - x) ≤ φ z := by
      have e : φ x + (z - x) = smooth w (fun v => ramp s (width s t) v + (z - x)) x := by
        unfold φ smooth
        simp only [mul_add]
        rw [integral_add (integrable_mul hw gc), integral_mul_const, hw.total, one_mul]
        exact (hw.smooth.continuous.integrable_of_hasCompactSupport hw.compact).mul_const _
      rw [e]
      refine smooth_mono hw (gc.add continuous_const) gc fun y hy => ?_
      have h := ramp_add_le (s := s) (d := width s t) (v := x - y) (h := z - x)
        (one_le_rampSlope hs (width_mem hs t).1 (width_mem hs t).2) (width_mem hs t).1
        (by linarith [(abs_lt.1 hy).2]) (by linarith)
      rwa [show x - y + (z - x) = z - y by ring] at h
    rw [slope_def_field, one_le_div (by linarith)]
    linarith
  have even : deriv φ (-u) = deriv φ u := by
    have odd : (fun x => φ (-x)) = fun x => -φ x :=
      funext (smooth_neg hw (ramp_neg s (width s t)))
    have h := deriv_comp_neg φ u
    rw [odd, deriv.fun_neg] at h
    exact (neg_inj.1 h).symm
  rcases le_total 0 u with h0 | h0
  · exact pos u (by rwa [abs_of_nonneg h0] at hu)
  · rw [← even]
    exact pos (-u) (by rwa [abs_of_nonpos h0] at hu)

end JoinContRadialMap

open JoinContRadialMap in
/-- The smooth radial compression family. -/
theorem JoinContRadialMap.proof : JoinContRadialMap.Stmt := by
  intro s δ hs hδ hδs
  obtain ⟨w, hw⟩ := exists_weight hδ
  have flat : ∀ t u, |u| ≤ width s t - δ → smooth w (ramp s (width s t)) u = 0 := by
    intro t u hu
    have zero : ∀ y, |y| < δ → ramp s (width s t) (u - y) = 0 := fun y hy =>
      ramp_eq_zero (rampSlope_nonneg hs t) ((abs_sub u y).trans (by linarith))
    have gc := continuous_member hs t
    refine le_antisymm ?_ ?_
    · exact (smooth_mono hw gc continuous_const (v := u) fun y hy =>
        (zero y hy).le).trans_eq (smooth_const hw 0)
    · exact (smooth_const hw 0).symm.trans_le
        (smooth_mono hw continuous_const gc (u := u) fun y hy => (zero y hy).ge)
  refine ⟨fun t => smooth w (ramp s (width s t)), fun u => ?_, fun u hu => ?_,
    fun t ht => ⟨contDiff_smooth hw (continuous_member hs t), fun u hu => ?_,
      fun u => deriv_bounds hw hs t u, width s t, width_mem hs t, flat t,
      fun u hu => one_le_deriv hw hs t hu⟩, ?_, fun t ht t' ht' u => ?_⟩
  · have e : ramp s (width s 0) = fun v => v := by
      rw [width_of_mem (by simp), mul_zero]
      exact funext (ramp_zero hs)
    simp only [e, smooth_id hw]
  · refine flat 1 u ?_
    rw [width_of_mem (by simp)]
    linarith
  · have gc := continuous_member hs t
    have same : ∀ y, |y| < δ → ramp s (width s t) (u - y) = u - y := fun y hy =>
      ramp_eq_self hs (width_mem hs t).1 (width_mem hs t).2
        (by linarith [abs_sub_abs_le_abs_sub u y])
    have ic : Continuous fun v : ℝ => v := continuous_id
    refine Eq.trans (le_antisymm ?_ ?_) (smooth_id hw u)
    · exact smooth_mono hw gc ic fun y hy => (same y hy).le
    · exact smooth_mono hw ic gc fun y hy => (same y hy).ge
  · have e : (fun p : ℝ × ℝ => deriv (smooth w (ramp s (width s p.1))) p.2) =
        fun p => ∫ y in Icc (-δ) δ, deriv w y * ramp s (width s p.1) (p.2 - y) :=
      funext fun p => deriv_smooth hw (continuous_member hs p.1) p.2
    rw [e]
    refine (continuous_parametric_integral_of_continuous ?_ isCompact_Icc).continuousOn
    have dw : Continuous (deriv w) :=
      hw.smooth.continuous_deriv (WithTop.coe_le_coe.2 le_top)
    exact (dw.comp continuous_snd).mul ((continuous_family hs).comp
      ((continuous_fst.comp continuous_fst).prodMk
        ((continuous_snd.comp continuous_fst).sub continuous_snd)))
  · refine abs_smooth_sub hw (continuous_member hs t) (continuous_member hs t') fun y => ?_
    refine (abs_ramp_sub_le hs (width_mem hs t).1 (width_mem hs t).2 (width_mem hs t').1
      (width_mem hs t').2 _).trans ?_
    rw [width_of_mem ht, width_of_mem ht', ← mul_sub, abs_mul, abs_of_pos (by linarith : 0 < 2 * s)]
    nlinarith [abs_nonneg (t - t')]

end SigmaModel
