module

public import KPZ.Proofs.SHF.Coupling.RadialLog
import KPZ.Proofs.Sanity
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLogEqCircleAverage
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# The logarithmic potential of `ρ` (SHF paper, Lemma 5.1(i))

Source: `paper-shf/sections/05-coupling.tex:30` ("by the mean value property its integral
against `ρ(x) dx` is ...").

For `|x| ≤ 1`, `∫ ρ(y) log|x - y| dy = 2π ∫₀¹ s ρ̃(s) log max(s, |x|) ds`
(`integral_autocorr_mul_log`). The proof uses polar coordinates in `ℂ` and the circle average
`⨍_{|z| = s} log|z - a| = log max(s, |a|)` (Mathlib's
`circleAverage_log_norm_sub_const_eq_log_radius_add_posLog`), the mean value property of the
logarithm used in the paper. The radial symmetry of `ρ` enters through `ρ(x) = ρ̃(|x|)`.
-/

open MeasureTheory Set Real

namespace KPZ.SHF.Coupling

public noncomputable section

/-- The identification `ℂ ≃ ℝ²` (an isometry, hence measure preserving). -/
private abbrev cplx : ℂ ≃ₗᵢ[ℝ] Plane := Complex.orthonormalBasisOneI.repr

private theorem measurePreserving_cplx : MeasurePreserving cplx :=
  LinearIsometryEquiv.measurePreserving cplx

private theorem hasCompactSupport_radialDensity (η : Mollifier) :
    HasCompactSupport (radialDensity η) :=
  HasCompactSupport.intro (isCompact_Icc (a := -(1 / 4 : ℝ)) (b := 1 / 4)) fun s hs => by
    refine radialDensity_eq_zero η ?_
    rw [mem_Icc, not_and_or, not_le, not_le] at hs
    rcases hs with hs | hs
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; exact hs

private theorem bounded_radialDensity (η : Mollifier) :
    ∃ C, ∀ s, ‖radialDensity η s‖ ≤ C :=
  (continuous_radialDensity η).bounded_above_of_compact_support (hasCompactSupport_radialDensity η)

/-- `log` cut off beyond the radius two. -/
private def cutLog : ℝ → ℝ := (Iic (2 : ℝ)).indicator Real.log

private theorem integrable_cutLog_norm : Integrable (fun z : ℂ => cutLog ‖z‖) := by
  rw [integrable_fun_norm_addHaar (volume : Measure ℂ), Complex.finrank_real_complex]
  have he : (fun y : ℝ => y ^ (2 - 1) • cutLog y) =
      (Iic (2 : ℝ)).indicator (fun y => y * Real.log y) := by
    funext y
    simp only [cutLog, Nat.reduceSub, pow_one, smul_eq_mul, indicator]
    split_ifs <;> simp
  rw [he, integrableOn_indicator_iff measurableSet_Iic]
  exact Real.continuous_mul_log.integrableOn_Icc.mono_set fun y hy => ⟨hy.2.le, hy.1⟩

/-- The integrand on `ℂ`. -/
private def logIntegrand (η : Mollifier) (a : ℂ) (z : ℂ) : ℝ :=
  radialDensity η ‖z‖ * Real.log ‖z - a‖

private theorem logIntegrand_eq (η : Mollifier) {a : ℂ} (ha : ‖a‖ ≤ 1) (z : ℂ) :
    logIntegrand η a z = radialDensity η ‖z‖ * cutLog ‖z - a‖ := by
  unfold logIntegrand
  by_cases hz : ‖z‖ ≤ 1 / 4
  · have h2 : ‖z - a‖ ≤ 2 := (norm_sub_le z a).trans (by linarith)
    simp only [cutLog, indicator_of_mem (mem_Iic.mpr h2)]
  · rw [radialDensity_eq_zero η (by rw [abs_norm]; linarith), zero_mul, zero_mul]

private theorem measurable_logIntegrand (η : Mollifier) (a : ℂ) :
    Measurable (logIntegrand η a) :=
  ((continuous_radialDensity η).measurable.comp measurable_norm).mul
    (Real.measurable_log.comp (measurable_norm.comp (measurable_id.sub_const a)))

private theorem integrable_logIntegrand (η : Mollifier) {a : ℂ} (ha : ‖a‖ ≤ 1) :
    Integrable (logIntegrand η a) := by
  obtain ⟨C, hC⟩ := bounded_radialDensity η
  have h := (integrable_cutLog_norm.comp_sub_right a).bdd_mul (c := C)
    ((continuous_radialDensity η).comp continuous_norm).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => hC _)
  exact h.congr (Filter.Eventually.of_forall fun z => (logIntegrand_eq η ha z).symm)

/-- `log s + log⁺(s⁻¹ |a|) = log max(s, |a|)` for `s > 0`. -/
private theorem log_add_posLog {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t) :
    Real.log s + log⁺ (s⁻¹ * t) = Real.log (max s t) := by
  rcases le_total t s with h | h
  · rw [max_eq_left h, (posLog_eq_zero_iff _).mpr, add_zero]
    rw [abs_mul, abs_inv, abs_of_pos hs, abs_of_nonneg ht]
    exact inv_mul_le_one_of_le₀ h hs.le
  · rw [max_eq_right h, posLog_eq_log (by
      rw [abs_mul, abs_inv, abs_of_pos hs, abs_of_nonneg ht, le_inv_mul_iff₀ hs, mul_one]
      exact h),
      Real.log_mul (inv_ne_zero hs.ne') (hs.trans_le h).ne', Real.log_inv]
    ring

private theorem polar_eq_circleMap (p : ℝ × ℝ) :
    Complex.polarCoord.symm p = circleMap 0 p.1 p.2 := by
  rw [Complex.polarCoord_symm_apply, circleMap, zero_add, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]

private theorem measurable_polarCoord_symm : Measurable (Complex.polarCoord.symm) := by
  have h : ⇑Complex.polarCoord.symm =
      fun p : ℝ × ℝ => (p.1 : ℂ) * ((Real.cos p.2 : ℂ) + (Real.sin p.2 : ℂ) * Complex.I) :=
    funext Complex.polarCoord_symm_apply
  rw [h]
  fun_prop

/-- The circle integral over `(-π, π)`: `∫ log|r e^{iθ} - a| dθ = 2π log max(r, |a|)`. -/
private theorem integral_angle (a : ℂ) {r : ℝ} (hr : 0 < r) :
    ∫ θ in Ioo (-π) π, Real.log ‖Complex.polarCoord.symm (r, θ) - a‖ =
      2 * π * Real.log (max r ‖a‖) := by
  have hav := circleAverage_log_norm_sub_const_eq_log_radius_add_posLog (c := 0) (a := a)
    hr.ne'
  rw [zero_sub, norm_neg, log_add_posLog hr (norm_nonneg a), circleAverage_def,
    smul_eq_mul] at hav
  have hper : Function.Periodic (fun θ => Real.log ‖circleMap 0 r θ - a‖) (2 * π) :=
    fun θ => by simp only [periodic_circleMap 0 r θ]
  have h2 := hper.intervalIntegral_add_eq (-π) 0
  rw [zero_add, show -π + 2 * π = π by ring] at h2
  simp_rw [polar_eq_circleMap]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [pi_pos]),
    h2, ← hav]
  field_simp

/-- **The logarithmic potential of `ρ`**: for `|x| ≤ 1`,
`∫ ρ(y) log|x - y| dy = 2π ∫₀¹ s ρ̃(s) log max(s, |x|) ds`. -/
theorem integral_autocorr_mul_log (η : Mollifier) {x : Plane} (hx : ‖x‖ ≤ 1) :
    ∫ y, η.autocorr y * Real.log ‖x - y‖ = 2 * π * logMaxPotential η ‖x‖ := by
  set a : ℂ := cplx.symm x with ha_def
  have ha : ‖a‖ = ‖x‖ := by rw [ha_def, LinearIsometryEquiv.norm_map]
  -- to `ℂ`
  have h1 : ∫ y, η.autocorr y * Real.log ‖x - y‖ = ∫ z, logIntegrand η a z := by
    rw [← measurePreserving_cplx.integral_comp cplx.toHomeomorph.measurableEmbedding]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only [logIntegrand, autocorr_eq_radialDensity, LinearIsometryEquiv.norm_map]
    rw [show x = cplx a by rw [ha_def, LinearIsometryEquiv.apply_symm_apply], ← map_sub,
      LinearIsometryEquiv.norm_map, norm_sub_rev]
  -- polar coordinates
  have hint := integrable_logIntegrand η (ha.trans_le hx)
  have htarget : polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-π) π := rfl
  rw [h1, ← Complex.integral_comp_polarCoord_symm, htarget]
  have hprod : IntegrableOn (fun p : ℝ × ℝ => p.1 • logIntegrand η a (Complex.polarCoord.symm p))
      (Ioi 0 ×ˢ Ioo (-π) π) := by
    refine ⟨(measurable_fst.smul ((measurable_logIntegrand η a).comp
      measurable_polarCoord_symm)).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, ← htarget]
    calc
      _ = ∫⁻ p in polarCoord.target,
            ENNReal.ofReal p.1 • ‖logIntegrand η a (Complex.polarCoord.symm p)‖ₑ := by
        refine setLIntegral_congr_fun polarCoord.open_target.measurableSet
          fun p hp => ?_
        rw [smul_eq_mul, enorm_mul, Real.enorm_of_nonneg hp.1.le, smul_eq_mul]
      _ = ∫⁻ z, ‖logIntegrand η a z‖ₑ :=
        Complex.lintegral_comp_polarCoord_symm (fun z => ‖logIntegrand η a z‖ₑ)
      _ < ⊤ := hint.hasFiniteIntegral
  rw [Measure.volume_eq_prod] at hprod ⊢
  rw [setIntegral_prod _ hprod]
  have hinner (r : ℝ) (hr : r ∈ Ioi (0 : ℝ)) :
      ∫ θ in Ioo (-π) π, (r, θ).1 • logIntegrand η a (Complex.polarCoord.symm (r, θ)) =
        2 * π * (r * radialDensity η r * Real.log (max r ‖x‖)) := by
    have hr' : 0 < r := hr
    simp only [logIntegrand, Complex.norm_polarCoord_symm, abs_of_pos hr', smul_eq_mul]
    simp_rw [← mul_assoc]
    rw [integral_const_mul, integral_angle a hr', ha]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_const_mul]
  congr 1
  rw [logMaxPotential_def, intervalIntegral.integral_of_le zero_le_one]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
    fun s hs => ?_
  have hs₁ : 1 < s := by
    rcases hs with ⟨hs₀, hs₁⟩
    rw [mem_Ioc, not_and_or, not_lt, not_le] at hs₁
    exact hs₁.resolve_left (not_le.mpr hs₀)
  rw [radialDensity_eq_zero η (by rw [abs_of_pos (by linarith)]; linarith), mul_zero, zero_mul]

end

end KPZ.SHF.Coupling
