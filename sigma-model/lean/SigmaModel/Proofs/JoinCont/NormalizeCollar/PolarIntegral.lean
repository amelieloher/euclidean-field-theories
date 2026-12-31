module

public import SigmaModel.Defs.JoinCont.Annulus
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Integration on annuli in log-polar coordinates (C1, P2:L4207–4219) -/

public section

open Set MeasureTheory
open scoped Interval

namespace SigmaModel.JoinContNormalizeCollar

noncomputable section

private abbrev planeRepr : ℂ ≃ₗᵢ[ℝ] E2 := Complex.orthonormalBasisOneI.repr

private def polarPoint (r θ : ℝ) : E2 := planeRepr (Complex.polarCoord.symm (r, θ))

private theorem polarPoint_eq (r θ : ℝ) :
    polarPoint r θ = r • WithLp.toLp 2 ![Real.cos θ, Real.sin θ] := by
  rw [polarPoint, Complex.polarCoord_symm_apply]
  ext i
  rw [Complex.orthonormalBasisOneI_repr_apply]
  fin_cases i <;>
    simp [Complex.mul_re, Complex.mul_im, Complex.cos_ofReal_re, Complex.sin_ofReal_re]

private theorem polarPoint_norm (r θ : ℝ) : ‖polarPoint r θ‖ = |r| := by
  rw [polarPoint, LinearIsometryEquiv.norm_map, Complex.norm_polarCoord_symm]

private theorem continuous_polarPoint : Continuous (fun p : ℝ × ℝ => polarPoint p.1 p.2) := by
  apply planeRepr.continuous.comp
  change Continuous (fun p : ℝ × ℝ => Complex.polarCoord.symm p)
  simp only [Complex.polarCoord_symm_apply]
  fun_prop

private theorem annulus_integral_polar {a b : ℝ} (ha : 0 < a) (f : E2 → ℝ) :
    (∫ x in joinContAnnulus a b, f x) =
      ∫ p in Ioo a b ×ˢ Ioo (-Real.pi) Real.pi, p.1 * f (polarPoint p.1 p.2) := by
  let S := joinContAnnulus a b
  let T := Complex.polarCoord.target
  let U := {p : ℝ × ℝ | p.1 ∈ Ioo a b}
  have hS : MeasurableSet S := (measurableSet_Ioo.preimage continuous_norm.measurable)
  have hU : MeasurableSet U := measurableSet_Ioo.preimage measurable_fst
  have hrepr := Complex.orthonormalBasisOneI.measurePreserving_repr
  rw [← integral_indicator hS,
    ← hrepr.integral_comp planeRepr.toHomeomorph.measurableEmbedding,
    ← Complex.integral_comp_polarCoord_symm]
  change (∫ p in T, p.1 * (S.indicator f (polarPoint p.1 p.2))) = _
  calc
    _ = ∫ p in T, U.indicator (fun p => p.1 * f (polarPoint p.1 p.2)) p := by
      apply setIntegral_congr_fun Complex.polarCoord.open_target.measurableSet
      intro p hp
      have hp' : 0 < p.1 := hp.1
      have he : polarPoint p.1 p.2 ∈ S ↔ p ∈ U := by
        change (a < ‖polarPoint p.1 p.2‖ ∧ ‖polarPoint p.1 p.2‖ < b) ↔ _
        rw [polarPoint_norm, abs_of_pos hp']
        rfl
      by_cases h : p ∈ U
      · simp only [indicator_of_mem h, indicator_of_mem (he.mpr h)]
      · simp [indicator_of_notMem h, indicator_of_notMem (fun hp => h (he.mp hp))]
    _ = _ := by
      rw [integral_indicator hU, Measure.restrict_restrict hU]
      have he : U ∩ T = Ioo a b ×ˢ Ioo (-Real.pi) Real.pi := by
        ext p
        change ((a < p.1 ∧ p.1 < b) ∧ 0 < p.1 ∧ p.2 ∈ Ioo (-Real.pi) Real.pi) ↔ _
        exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, ha.trans h.1.1, h.2⟩⟩
      rw [he]

private def radiusIntegrand (f : E2 → ℝ) (r θ : ℝ) : ℝ := r * f (polarPoint r θ)

private def radiusAverage (f : E2 → ℝ) (r : ℝ) : ℝ :=
  ∫ θ in -Real.pi..Real.pi, radiusIntegrand f r θ

private def clampRadius (B r : ℝ) : ℝ := max 0 (min r B)

private def clampedIntegrand (B : ℝ) (f : E2 → ℝ) (r θ : ℝ) : ℝ :=
  r * f (polarPoint (clampRadius B r) θ)

private theorem continuous_clamped {B : ℝ} (hB : 0 ≤ B) {f : E2 → ℝ}
    (hf : ContinuousOn f (joinContDisk B)) :
    Continuous (Function.uncurry (clampedIntegrand B f)) := by
  have hc : Continuous (clampRadius B) := continuous_const.max (continuous_id.min continuous_const)
  have hc₁ : Continuous (fun p : ℝ × ℝ => clampRadius B p.1) :=
    hc.comp (continuous_fst : Continuous (Prod.fst : ℝ × ℝ → ℝ))
  have hc₂ : Continuous (fun p : ℝ × ℝ => (clampRadius B p.1, p.2)) :=
    hc₁.prodMk (continuous_snd : Continuous (Prod.snd : ℝ × ℝ → ℝ))
  have hp := continuous_polarPoint.comp hc₂
  have hm (p : ℝ × ℝ) :
      ((fun q : ℝ × ℝ => polarPoint q.1 q.2) ∘ fun q => (clampRadius B q.1, q.2)) p ∈
        joinContDisk B := by
    change polarPoint (clampRadius B p.1) p.2 ∈ joinContDisk B
    rw [joinContDisk, Metric.mem_closedBall, dist_zero_right, polarPoint_norm, clampRadius,
      abs_of_nonneg (le_max_left _ _)]
    exact max_le hB (min_le_right _ _)
  have hcf := hf.comp_continuous hp hm
  exact continuous_fst.mul hcf

private theorem clamped_eq {B r : ℝ} (h₀ : 0 ≤ r) (hB : r ≤ B) (f : E2 → ℝ) (θ : ℝ) :
    clampedIntegrand B f r θ = radiusIntegrand f r θ := by
  rw [clampedIntegrand, clampRadius, min_eq_left hB, max_eq_right h₀, radiusIntegrand]

private theorem continuous_radiusAverage {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {f : E2 → ℝ} (hf : ContinuousOn f (joinContDisk b)) :
    ContinuousOn (radiusAverage f) (Icc a b) := by
  have hc := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) (continuous_clamped hb hf) (-Real.pi) Real.pi
  refine hc.continuousOn.congr fun r hr => ?_
  exact intervalIntegral.integral_congr fun θ _ => (clamped_eq (ha.trans hr.1) hr.2 f θ).symm

private theorem radiusIntegrand_integrable {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {f : E2 → ℝ} (hf : ContinuousOn f (joinContDisk b)) :
    IntegrableOn (Function.uncurry (radiusIntegrand f))
      (Ioo a b ×ˢ Ioo (-Real.pi) Real.pi) (volume.prod volume) := by
  have h := (continuous_clamped hb hf).continuousOn.integrableOn_compact
    (μ := volume.prod volume)
    (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc a b ×ˢ Icc (-Real.pi) Real.pi))
  refine (h.mono_set (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)).congr_fun
    (fun p hp => clamped_eq (ha.trans hp.1.1.le) hp.1.2.le f p.2)
    (measurableSet_Ioo.prod measurableSet_Ioo)

private theorem annulus_integral_radius {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {f : E2 → ℝ}
    (hf : ContinuousOn f (joinContDisk b)) :
    (∫ x in joinContAnnulus a b, f x) = ∫ r in a..b, radiusAverage f r := by
  rw [annulus_integral_polar ha, Measure.volume_eq_prod]
  change (∫ p in Ioo a b ×ˢ Ioo (-Real.pi) Real.pi,
    Function.uncurry (radiusIntegrand f) p ∂volume.prod volume) = _
  rw [setIntegral_prod _ (radiusIntegrand_integrable ha.le (ha.le.trans hab) hf)]
  simp only [radiusAverage, intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
  rfl

private theorem log_radius_average (u : ℝ) (f : E2 → ℝ) :
    radiusAverage f (Real.exp u) * Real.exp u =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (Real.exp u) ^ 2 * f (joinPolar u θ) := by
  rw [radiusAverage, ← intervalIntegral.integral_mul_const]
  have hper : Function.Periodic (fun θ => (Real.exp u) ^ 2 * f (joinPolar u θ))
      (2 * Real.pi) := by
    intro θ
    have hp : joinPolar u (θ + 2 * Real.pi) = joinPolar u θ := by
      simp only [joinPolar, Real.cos_periodic θ, Real.sin_periodic θ]
    exact congrArg (fun p => (Real.exp u) ^ 2 * f p) hp
  have hperiod := hper.intervalIntegral_add_eq (-Real.pi) 0
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] at hperiod
  rw [← hperiod]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  rw [radiusIntegrand, polarPoint_eq, joinPolar]
  ring

/-- Log-polar integration on an annulus for an integrand continuous on its closed outer disk. -/
theorem annulus_integral_log_polar {a b : ℝ} (hab : a ≤ b) {f : E2 → ℝ}
    (hf : ContinuousOn f (joinContDisk (Real.exp b))) :
    (∫ x in joinContAnnulus (Real.exp a) (Real.exp b), f x) =
      ∫ u in a..b, ∫ θ in (0 : ℝ)..(2 * Real.pi), (Real.exp u) ^ 2 * f (joinPolar u θ) := by
  rw [annulus_integral_radius (Real.exp_pos a) (Real.exp_le_exp.mpr hab) hf]
  have hg : ContinuousOn (radiusAverage f) (Real.exp '' uIcc a b) := by
    apply (continuous_radiusAverage (Real.exp_pos a).le (Real.exp_pos b).le hf).mono
    rintro _ ⟨u, hu, rfl⟩
    rw [uIcc_of_le hab] at hu
    exact ⟨Real.exp_le_exp.mpr hu.1, Real.exp_le_exp.mpr hu.2⟩
  rw [← intervalIntegral.integral_comp_mul_deriv' (fun u _ => Real.hasDerivAt_exp u)
    Real.continuous_exp.continuousOn hg]
  exact intervalIntegral.integral_congr fun u _ => log_radius_average u f

end

end SigmaModel.JoinContNormalizeCollar
