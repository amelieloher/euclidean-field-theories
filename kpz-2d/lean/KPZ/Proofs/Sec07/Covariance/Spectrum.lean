module

public import KPZ.Defs.MatrixMeasurements
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import KPZ.Proofs.Sanity

/-! Fourier estimates on the mollifier factors of Lemma 7.3. -/

noncomputable section

open MeasureTheory
open scoped FourierTransform InnerProductSpace SchwartzMap

namespace KPZ.Covariance

public theorem mollifierCompact (η : Mollifier) : HasCompactSupport (η : Plane → ℝ) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) η.support_subset

private theorem cosineIntegrable (η : Mollifier) (k : Plane) :
    Integrable (fun x => η x * Real.cos ⟪k, x⟫_ℝ) := by
  have hc : Continuous (fun x => η x * Real.cos ⟪k, x⟫_ℝ) :=
    η.contDiff.continuous.mul (by fun_prop)
  refine ((η.integrable)).mono' hc.aestronglyMeasurable <| Filter.Eventually.of_forall fun x => by
    rw [norm_mul, Real.norm_of_nonneg (η.nonneg x)]
    exact mul_le_of_le_one_right (η.nonneg x) (Real.abs_cos_le_one _)

public theorem cosineTransform_zero (η : Mollifier) : cosineTransform η 0 = 1 := by
  simpa [cosineTransform] using η.integral_eq_one

public theorem abs_cosineTransform_le_one (η : Mollifier) (k : Plane) :
    |cosineTransform η k| ≤ 1 := by
  rw [← η.integral_eq_one]
  exact (norm_integral_le_integral_norm _).trans
    (integral_mono (cosineIntegrable η k).norm ((η.integrable)) fun x => by
      rw [norm_mul, Real.norm_of_nonneg (η.nonneg x)]
      exact mul_le_of_le_one_right (η.nonneg x) (Real.abs_cos_le_one _))

public theorem cosineTransform_lower (η : Mollifier) {R : ℝ}
    (hs : Function.support η.toFun ⊆ Metric.closedBall 0 R)
    {k : Plane} {a : ℝ} (ha : ‖k‖ * R ≤ a) (hap : a ≤ Real.pi) :
    Real.cos a ≤ cosineTransform η k := by
  calc
    Real.cos a = ∫ x, η x * Real.cos a := by
      rw [integral_mul_const, η.integral_eq_one, one_mul]
    _ ≤ cosineTransform η k := by
      refine integral_mono (((η.integrable)).mul_const _) (cosineIntegrable η k) fun x => ?_
      by_cases hx : x ∈ Function.support η.toFun
      · apply mul_le_mul_of_nonneg_left _ (η.nonneg x)
        nth_rw 2 [← Real.cos_abs]
        have hR : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hs hx
        have h : |⟪k, x⟫_ℝ| ≤ a :=
          (abs_real_inner_le_norm k x).trans ((mul_le_mul_of_nonneg_left hR (norm_nonneg k)).trans ha)
        exact Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg _, h.trans hap⟩
          ⟨(abs_nonneg _).trans h, hap⟩ h
      · rw [Function.notMem_support.mp hx, zero_mul, zero_mul]

public def cosineSchwartz (η : Mollifier) : 𝓢(Plane, ℝ) :=
  let f := (mollifierCompact η).toSchwartzMap η.contDiff
  let g := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (ContinuousLinearEquiv.smulLeft (M₁ := Plane) (Units.mk0 (2 * Real.pi)⁻¹ (by positivity)))
  SchwartzMap.postcompCLM Complex.reCLM (g (𝓕 (SchwartzMap.postcompCLM
    Complex.ofRealCLM f)))

public theorem cosineSchwartz_apply (η : Mollifier) (k : Plane) :
    cosineSchwartz η k = cosineTransform η k := by
  simp only [cosineSchwartz, SchwartzMap.postcompCLM_apply, SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
    SchwartzMap.fourier_coe, Function.comp_apply]
  change Complex.reCLM (𝓕 (fun x : Plane => (η x : ℂ)) ((2 * Real.pi)⁻¹ • k)) = _
  rw [Real.fourier_eq']
  have hphase (x : Plane) : -2 * Real.pi * ⟪x, (2 * Real.pi)⁻¹ • k⟫_ℝ = -⟪k, x⟫_ℝ := by
    rw [real_inner_smul_right, real_inner_comm x k]
    field_simp [Real.pi_ne_zero]
  simp_rw [hphase]
  have hc : Continuous (fun x : Plane => (η x : ℂ)) :=
    Complex.continuous_ofReal.comp η.contDiff.continuous
  rw [← Complex.reCLM.integral_comp_comm]
  · apply integral_congr_ae
    filter_upwards with x
    rw [Complex.exp_mul_I]
    simp [Complex.mul_re, ← Complex.ofReal_cos, mul_comm]
  · have hm : Continuous (fun x : Plane => Complex.exp ((↑(-⟪k, x⟫_ℝ)) * Complex.I)
          • (η x : ℂ)) :=
      (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (by fun_prop)).mul continuous_const)).smul hc
    exact Integrable.mono' ((η.integrable)) hm.aestronglyMeasurable <|
      Filter.Eventually.of_forall fun x => by
        simp [Complex.norm_exp, Real.norm_of_nonneg (η.nonneg x)]

private theorem one_sub_cosineTransform_le (η : Mollifier) (k : Plane) :
    1 - cosineTransform η k ≤ ‖k‖ ^ 2 / 128 := by
  have h (x : Plane) : η x * (1 - ‖k‖ ^ 2 / 128) ≤ η x * Real.cos ⟪k, x⟫_ℝ := by
    by_cases hx : x ∈ Function.support η.toFun
    · have hR : ‖x‖ ≤ 1 / 8 := by
        simpa [Metric.mem_closedBall, dist_zero_right] using η.support_subset hx
      have hb := (abs_real_inner_le_norm k x).trans (mul_le_mul_of_nonneg_left hR (norm_nonneg k))
      have hs := pow_le_pow_left₀ (abs_nonneg _) hb 2
      rw [sq_abs] at hs
      apply mul_le_mul_of_nonneg_left _ (η.nonneg x)
      linarith [Real.one_sub_sq_div_two_le_cos (x := ⟪k, x⟫_ℝ)]
    · rw [Function.notMem_support.mp hx, zero_mul, zero_mul]
  have hi := integral_mono (((η.integrable)).mul_const (1 - ‖k‖ ^ 2 / 128))
    (cosineIntegrable η k) h
  rw [integral_mul_const, η.integral_eq_one, one_mul] at hi
  unfold cosineTransform
  linarith

public theorem cosineTransform_cutoff (η : Mollifier) (d : ℝ) (k : Plane) :
    0 ≤ 1 - cosineTransform η (d • k) ^ 6 ∧
    1 - cosineTransform η (d • k) ^ 6 ≤ d ^ 2 * ‖k‖ ^ 2 := by
  let a := cosineTransform η (d • k)
  have ha : |a| ≤ 1 := abs_cosineTransform_le_one η _
  have hx : 0 ≤ 1 - a := sub_nonneg.mpr ((le_abs_self a).trans ha)
  have hp (n : ℕ) : a ^ n ≤ 1 := calc
    a ^ n ≤ |a ^ n| := le_abs_self _
    _ ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) ha
  have hs : a ^ 5 + a ^ 4 + a ^ 3 + a ^ 2 + a + 1 ≤ 6 := by
    linarith only [hp 5, hp 4, hp 3, hp 2, (le_abs_self a).trans ha]
  refine ⟨sub_nonneg.mpr (hp 6), ?_⟩
  have hh : 1 - a ≤ d ^ 2 * ‖k‖ ^ 2 / 128 := by
    simpa only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] using
      one_sub_cosineTransform_le η (d • k)
  change 1 - a ^ 6 ≤ _
  calc
    1 - a ^ 6 = (1 - a) * (a ^ 5 + a ^ 4 + a ^ 3 + a ^ 2 + a + 1) := by ring
    _ ≤ (1 - a) * 6 := mul_le_mul_of_nonneg_left hs hx
    _ ≤ d ^ 2 * ‖k‖ ^ 2 := by nlinarith only [hh, mul_nonneg (sq_nonneg d) (sq_nonneg ‖k‖)]

end KPZ.Covariance
