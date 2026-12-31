module

public import Phi44Eps.Defs.S9.Chain
public import Phi44Eps.Proofs.S9.Size.Family
import Phi44Eps.Proofs.S8.Cutoff.Profile
import Phi44Eps.Proofs.S9.ChainExists.HeatNoise
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# The kernel `D_{r,R}` as a mixture of heat kernels

Paper `paper/phi44eps.tex`, e.DR (line 179) and line 2954: `D_{r,R} = c_α ∫_{r²}^{R²} p_t t^{-1-α/2} dt`. So `D_{r,R} = ∫ p_t dκ(t)` with a measure `κ` on the times between `r²` and `R²`, whose mass is at most `d_r ≤ r^{-α}`
(`exists_window`). The identity `window_eq` is that of `S9/ChainExists/Existence.lean`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace Phi44Eps.Proofs.ObsSize

open ChainExists (windowTimes measurableSet_windowTimes windowTimes_subset integrableOn_heatWeight)

/-- `D_r - D_R` is the integral over the times `r² < t ≤ R²`. -/
private theorem window_eq {f : ℝ → ℝ} (hf : ∀ a, 0 < a → IntegrableOn f (Ioi a)) (c : ℝ) {r : ℝ} {R : ℝ≥0∞} (hr : r ∈ chainLengths R) :
    c * ∫ t in windowTimes r R, f t = c * (∫ t in Ioi (r ^ 2), f t) - if R = ⊤ then 0 else c * ∫ t in Ioi (R.toReal ^ 2), f t := by
  split_ifs with hR
  · have e : windowTimes r R = Ioi (r ^ 2) := ext fun t => ⟨fun ht => ht.1, fun ht => ⟨ht, fun h => absurd hR h⟩⟩
    rw [e, sub_zero]
  · have e : windowTimes r R = Ioc (r ^ 2) (R.toReal ^ 2) := ext fun t => ⟨fun ht => ⟨ht.1, ht.2 hR⟩, fun ht => ⟨ht.1, fun _ => ht.2⟩⟩
    have hle : r ≤ R.toReal := (ENNReal.ofReal_le_iff_le_toReal hR).1 hr.2
    rw [e, ← mul_sub, intervalIntegral.integral_Ioi_sub_Ioi (hf _ (pow_pos hr.1 2)) (pow_le_pow_left₀ hr.1.le hle 2),
      intervalIntegral.integral_of_le (pow_le_pow_left₀ hr.1.le hle 2)]

/-- `Γ ≥ 1` on `(0,1]`. -/
private theorem one_le_gamma {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) : 1 ≤ Real.Gamma s :=
  Real.Gamma_one.symm.le.trans (Real.Gamma_strictAntiOn_Ioc.antitoneOn ⟨hs, hs1⟩ ⟨one_pos, le_rfl⟩ hs1)

/-- `D_{r,R}` is a mixture of heat kernels at the times between `r²` and `R²`, with a mass at most `r^{-α}`. -/
theorem exists_window {X : Type} [AddCommGroup X] {p : ℝ → X → ℝ} (hp : HeatFamily p) {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 5) {r : ℝ} {R : ℝ≥0∞} (hr : r ∈ chainLengths R) :
    ∃ κ : Measure ℝ, IsFiniteMeasure κ ∧ (∀ᵐ t ∂κ, r ^ 2 ≤ t) ∧ (R ≠ ⊤ → ∀ᵐ t ∂κ, t ≤ R.toReal ^ 2) ∧ κ.real univ ≤ 1 * r ^ (-alphaExp ε) ∧
      ∀ x, mix κ p 0 x = subordConst ε * (∫ t in Ioi (r ^ 2), p t x * t ^ (-1 - alphaExp ε / 2)) -
        if R = ⊤ then 0 else subordConst ε * ∫ t in Ioi (R.toReal ^ 2), p t x * t ^ (-1 - alphaExp ε / 2) := by
  obtain ⟨hβ, hβ1⟩ := Cutoff.half_alphaExp_bounds hε hε1
  have hc := (Cutoff.subordConst_pos hε hε1).le
  have hr0 : 0 < r := hr.1
  have hr2 : 0 < r ^ 2 := pow_pos hr0 2
  let w : ℝ → ℝ := fun t => subordConst ε * t ^ (-1 - alphaExp ε / 2)
  have hw (t : ℝ) (ht : t ∈ windowTimes r R) : 0 ≤ w t := mul_nonneg hc (Real.rpow_nonneg (hr2.trans (windowTimes_subset r R ht)).le _)
  have mw : Measurable w := by fun_prop
  have iw : IntegrableOn w (Ioi (r ^ 2)) := (integrableOn_Ioi_rpow_of_lt (by linarith) hr2).const_mul _
  have hmass : ∫⁻ t in windowTimes r R, ENNReal.ofReal (w t) ≤ ENNReal.ofReal (1 * r ^ (-alphaExp ε)) := by
    refine (lintegral_mono_set (windowTimes_subset r R)).trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal iw ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun t ht => mul_nonneg hc (Real.rpow_nonneg (hr2.trans ht).le _)))]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [w]
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hr2, show -1 - alphaExp ε / 2 + 1 = -(alphaExp ε / 2) by ring, neg_div_neg_eq, ← Real.rpow_natCast, ← Real.rpow_mul hr0.le,
      show ((2 : ℕ) : ℝ) * -(alphaExp ε / 2) = -alphaExp ε by push_cast; ring, subordConst]
    have h1 := one_le_gamma (s := 1 - alphaExp ε / 2) (by linarith) (by linarith)
    have h2 : 0 ≤ r ^ (-alphaExp ε) := Real.rpow_nonneg hr0.le _
    have h3 : alphaExp ε / 2 / Real.Gamma (1 - alphaExp ε / 2) * (r ^ (-alphaExp ε) / (alphaExp ε / 2)) = (Real.Gamma (1 - alphaExp ε / 2))⁻¹ * r ^ (-alphaExp ε) := by
      have h4 : alphaExp ε / 2 ≠ 0 := by linarith
      generalize alphaExp ε / 2 = β at h4 ⊢
      field_simp
    rw [h3]
    exact mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ h1) h2
  let κ : Measure ℝ := (volume.restrict (windowTimes r R)).withDensity fun t => ENNReal.ofReal (w t)
  have hκu : κ univ = ∫⁻ t in windowTimes r R, ENNReal.ofReal (w t) := by simp only [κ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hκ : IsFiniteMeasure κ := ⟨by rw [hκu]; exact hmass.trans_lt ENNReal.ofReal_lt_top⟩
  have hac : κ ≪ volume.restrict (windowTimes r R) := withDensity_absolutelyContinuous _ _
  have hmem : ∀ᵐ t ∂κ, t ∈ windowTimes r R := hac.ae_le (ae_restrict_mem (measurableSet_windowTimes r R))
  refine ⟨κ, hκ, hmem.mono fun t ht => ht.1.le, fun hR => hmem.mono fun t ht => ht.2 hR, ?_, fun x => ?_⟩
  · refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    rw [hκu]
    exact hmass
  · have h1 : mix κ p 0 x = ∫ t in windowTimes r R, w t * p t x := by
      simp only [mix, sub_zero, κ]
      rw [integral_withDensity_eq_integral_toReal_smul mw.ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top)]
      refine setIntegral_congr_fun (measurableSet_windowTimes r R) fun t ht => ?_
      simp only [smul_eq_mul, ENNReal.toReal_ofReal (hw t ht)]
    have h2 := window_eq (fun a ha => integrableOn_heatWeight (β := alphaExp ε / 2) (by linarith) hp.cont hp.nonneg (fun t ht => hp.le_one ht) ha x) (subordConst ε) hr
    rw [← h2, h1, ← integral_const_mul]
    refine setIntegral_congr_fun (measurableSet_windowTimes r R) fun t _ => ?_
    simp only [w]
    ring

end Phi44Eps.Proofs.ObsSize
