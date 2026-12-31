module

public import KPZ.Defs.SHF.Measurements
import KPZ.Proofs.Common.GaussianKernels
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The spread of one measure as a logarithmic derivative (Step 1 of Proposition 5.3)

Source: `paper-shf/sections/05-coupling.tex:89` (Step 1 of the proof of Proposition 5.3, `p.meas`):
`∂_s p_s(y) = (|y|²/(2s²) - 1/s) p_s(y)`, `|∂_s p_s| ≤ C(s) p_{2s}`, so one may differentiate
`s ↦ ∫ p_s dν` under the integral, and `∫ (|y|²/2s) m^0_s(ν; dy) = 1 + s ∂_s F_s(ν, 0)`.
Integrating against `ds/s` over `[T, 2T]`:

`∫_T^{2T} (∫ |y|²/(2s) m^0_s(ν; dy)) ds/s = log 2 + F_{2T}(ν, 0) - F_T(ν, 0)`.

This file proves the identity for one (deterministic) measure `ν` with `∫ p_{8T} dν < ∞` and
`ν ≠ 0` (`spread_path`); the integrand is the value `ofReal (G s)` of a function `G` continuous on
`[T, 2T]`, which the random version needs for the joint measurability.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace KPZ.SHF.MeasurementsProof

/-- The time derivative of the heat kernel (copied from `Sec05/Free/Heat.lean`, where it is
private). -/
noncomputable def heatTimeDeriv (t : ℝ) (x : Plane) : ℝ :=
  heatKernel t x * (‖x‖ ^ 2 / (2 * t ^ 2) - t⁻¹)

theorem heat_hasDerivAt {t : ℝ} (ht : 0 < t) (x : Plane) :
    HasDerivAt (fun s => heatKernel s x) (heatTimeDeriv t x) t := by
  have hden := (hasDerivAt_id t).const_mul (2 * Real.pi)
  have hexp := ((hasDerivAt_const t (-‖x‖ ^ 2)).div
    ((hasDerivAt_id t).const_mul 2) (by positivity : 2 * t ≠ 0)).exp
  convert (hden.inv (by positivity : 2 * Real.pi * t ≠ 0)).mul hexp using 1
  · rfl
  · change (2 * Real.pi * t)⁻¹ * Real.exp (-‖x‖ ^ 2 / (2 * t)) *
        (‖x‖ ^ 2 / (2 * t ^ 2) - t⁻¹) =
        -(2 * Real.pi * 1) / (2 * Real.pi * t) ^ 2 * Real.exp (-‖x‖ ^ 2 / (2 * t)) +
        (2 * Real.pi * t)⁻¹ * (Real.exp (-‖x‖ ^ 2 / (2 * t)) *
          ((0 * (2 * t) - -‖x‖ ^ 2 * (2 * 1)) / (2 * t) ^ 2))
    field_simp
    ring

theorem heatKernel_pos' {t : ℝ} (ht : 0 < t) (x : Plane) : 0 < heatKernel t x := by
  unfold heatKernel; positivity

theorem continuous_heatKernel_space (t : ℝ) : Continuous (heatKernel t) := by
  unfold heatKernel; fun_prop

theorem heatKernel_zero_sub (t : ℝ) (x : Plane) : heatKernel t (0 - x) = heatKernel t x := by
  rw [heatKernel, heatKernel, zero_sub, norm_neg]

/-- `p_s ≤ (b/s) p_b` for `0 < s ≤ b`. -/
theorem heatKernel_le_of_le {s b : ℝ} (hs : 0 < s) (hsb : s ≤ b) (x : Plane) :
    heatKernel s x ≤ b / s * heatKernel b x := by
  have hb : 0 < b := hs.trans_le hsb
  have hpi := Real.pi_pos
  unfold heatKernel
  have he : Real.exp (-‖x‖ ^ 2 / (2 * s)) ≤ Real.exp (-‖x‖ ^ 2 / (2 * b)) := by
    apply Real.exp_le_exp.2
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg ‖x‖]
  have hc : b / s * (2 * Real.pi * b)⁻¹ = (2 * Real.pi * s)⁻¹ := by
    field_simp
  rw [← mul_assoc, hc]
  exact mul_le_mul_of_nonneg_left he (by positivity)

/-- `|x|²/(2s²) p_s(x) ≤ (4/s) p_{2s}(x)`. -/
theorem sq_mul_heatKernel_le {s : ℝ} (hs : 0 < s) (x : Plane) :
    ‖x‖ ^ 2 / (2 * s ^ 2) * heatKernel s x ≤ 4 / s * heatKernel (2 * s) x := by
  rw [heatKernel_double_time hs x]
  set u := ‖x‖ ^ 2 / (4 * s)
  have hu : 0 ≤ u := by positivity
  have hue : u * Real.exp (-‖x‖ ^ 2 / (4 * s)) ≤ 1 := by
    have h1 : -‖x‖ ^ 2 / (4 * s) = -u := by simp only [u]; ring
    rw [h1, Real.exp_neg]
    have hpos := Real.exp_pos u
    rw [mul_inv_le_iff₀ hpos, one_mul]
    linarith [Real.add_one_le_exp u]
  have hk : 0 ≤ heatKernel (2 * s) x := (heatKernel_pos' (by positivity) x).le
  have hsq : ‖x‖ ^ 2 / (2 * s ^ 2) = 2 / s * u := by simp only [u]; field_simp; ring
  rw [hsq]
  calc 2 / s * u * (2 * heatKernel (2 * s) x * Real.exp (-‖x‖ ^ 2 / (4 * s)))
      = 4 / s * heatKernel (2 * s) x * (u * Real.exp (-‖x‖ ^ 2 / (4 * s))) := by ring
    _ ≤ 4 / s * heatKernel (2 * s) x * 1 := by
        apply mul_le_mul_of_nonneg_left hue; positivity
    _ = 4 / s * heatKernel (2 * s) x := mul_one _

/-- `|∂_s p_s(x)| ≤ (6/s) p_{2s}(x)`. -/
theorem abs_heatTimeDeriv_le {s : ℝ} (hs : 0 < s) (x : Plane) :
    |heatTimeDeriv s x| ≤ 6 / s * heatKernel (2 * s) x := by
  have hp := heatKernel_pos' hs x
  have h1 := sq_mul_heatKernel_le hs x
  have h2 := heatKernel_le_of_le hs (by linarith : s ≤ 2 * s) x
  have h3 : 2 * s / s = 2 := by field_simp
  rw [h3] at h2
  have hq : 0 ≤ ‖x‖ ^ 2 / (2 * s ^ 2) * heatKernel s x := by positivity
  unfold heatTimeDeriv
  rw [abs_le]
  have hinv : 0 < s⁻¹ := inv_pos.2 hs
  have e1 : heatKernel s x * (‖x‖ ^ 2 / (2 * s ^ 2) - s⁻¹) =
      ‖x‖ ^ 2 / (2 * s ^ 2) * heatKernel s x - s⁻¹ * heatKernel s x := by ring
  have e2 : 6 / s * heatKernel (2 * s) x =
      4 / s * heatKernel (2 * s) x + s⁻¹ * (2 * heatKernel (2 * s) x) := by
    field_simp; ring
  rw [e1, e2]
  have h4 : s⁻¹ * heatKernel s x ≤ s⁻¹ * (2 * heatKernel (2 * s) x) :=
    mul_le_mul_of_nonneg_left h2 hinv.le
  have h5 : 0 ≤ s⁻¹ * heatKernel s x := by positivity
  have h6 : 0 ≤ 4 / s * heatKernel (2 * s) x := by
    have := heatKernel_pos' (by positivity : 0 < 2 * s) x; positivity
  constructor <;> linarith

/-- A finite heat mass makes the heat kernel integrable. -/
theorem integrable_heatKernel {ν : Measure Plane} {b : ℝ} (hb : 0 < b) (hfin : heatMass b ν 0 < ⊤) :
    Integrable (fun x => heatKernel b x) ν := by
  refine ⟨(continuous_heatKernel_space b).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal]
  · simpa only [heatMass, heatKernel_zero_sub] using hfin
  · exact ae_of_all _ fun x => (heatKernel_pos' hb x).le

/-- `∫ p_b dν = (heatMass b ν 0).toReal` and `heatMass b ν 0 = ofReal (∫ p_b dν)`. -/
theorem heatMass_eq_ofReal {ν : Measure Plane} {b : ℝ} (hb : 0 < b)
    (hfin : heatMass b ν 0 < ⊤) :
    heatMass b ν 0 = ENNReal.ofReal (∫ x, heatKernel b x ∂ν) := by
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_heatKernel hb hfin)
    (ae_of_all _ fun x => (heatKernel_pos' hb x).le)]
  simp only [heatMass, heatKernel_zero_sub]

theorem heatMass_pos_of_ne_zero {ν : Measure Plane} {b : ℝ} (hb : 0 < b) (hν : ν ≠ 0) :
    0 < heatMass b ν 0 := by
  unfold heatMass
  rw [lintegral_pos_iff_support]
  · have hsupp : Function.support (fun x => ENNReal.ofReal (heatKernel b (0 - x))) = univ := by
      ext x
      simp only [Function.mem_support, ne_eq, ENNReal.ofReal_eq_zero, not_le, mem_univ, iff_true]
      exact heatKernel_pos' hb _
    rw [hsupp, Measure.measure_univ_pos]
    exact hν
  · exact ENNReal.measurable_ofReal.comp
      ((continuous_heatKernel_space b).comp (continuous_const.sub continuous_id)).measurable

theorem ne_zero_of_heatMass_pos {ν : Measure Plane} {b : ℝ} (h : 0 < heatMass b ν 0) :
    ν ≠ 0 := by
  rintro rfl
  simp [heatMass] at h

/-- Domination on `[T/2, 3T]` by `p_{8T}`. -/
theorem heatKernel_le_eight {T s : ℝ} (hT : 0 < T) (hs : T / 2 ≤ s) (hs' : s ≤ 8 * T)
    (x : Plane) : heatKernel s x ≤ 16 * heatKernel (8 * T) x := by
  have hs0 : 0 < s := by linarith
  have h := heatKernel_le_of_le hs0 (by linarith : s ≤ 8 * T) x
  have hk := (heatKernel_pos' (by linarith : (0 : ℝ) < 8 * T) x).le
  have hq : 8 * T / s ≤ 16 := by rw [div_le_iff₀ hs0]; linarith
  exact h.trans (mul_le_mul_of_nonneg_right hq hk)

theorem abs_heatTimeDeriv_le_eight {T s : ℝ} (hT : 0 < T) (hs : T / 2 ≤ s) (hs' : s ≤ 3 * T)
    (x : Plane) : |heatTimeDeriv s x| ≤ 192 / T * heatKernel (8 * T) x := by
  have hs0 : 0 < s := by linarith
  have h1 := abs_heatTimeDeriv_le hs0 x
  have h2 := heatKernel_le_eight hT (by linarith : T / 2 ≤ 2 * s) (by linarith) x
  have hk := (heatKernel_pos' (by linarith : (0 : ℝ) < 8 * T) x).le
  have h6 : 6 / s ≤ 12 / T := by
    rw [div_le_div_iff₀ hs0 hT]; linarith
  calc |heatTimeDeriv s x| ≤ 6 / s * heatKernel (2 * s) x := h1
    _ ≤ 12 / T * (16 * heatKernel (8 * T) x) := by
        apply mul_le_mul h6 h2 (heatKernel_pos' (by linarith) x).le (by positivity)
    _ = 192 / T * heatKernel (8 * T) x := by ring

section Path

variable {ν : Measure Plane} {T : ℝ}

theorem heatMass_le_eight (hT : 0 < T) {s : ℝ} (hs : T / 2 ≤ s) (hs' : s ≤ 8 * T) :
    heatMass s ν 0 ≤ 16 * heatMass (8 * T) ν 0 := by
  unfold heatMass
  rw [← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_mono fun x => ?_
  rw [heatKernel_zero_sub, heatKernel_zero_sub, ← ENNReal.ofReal_ofNat 16,
    ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (heatKernel_le_eight hT hs hs' x)

theorem heatMass_lt_top_of (hT : 0 < T) (hfin : heatMass (8 * T) ν 0 < ⊤) {s : ℝ}
    (hs : T / 2 ≤ s) (hs' : s ≤ 8 * T) : heatMass s ν 0 < ⊤ :=
  (heatMass_le_eight hT hs hs').trans_lt (ENNReal.mul_lt_top (by simp) hfin)

/-- `∫ |x|²/(2s) p_s(x) ν(dx)`. -/
noncomputable def secondMoment (ν : Measure Plane) (s : ℝ) : ℝ :=
  ∫ x, heatKernel s x * (‖x‖ ^ 2 / (2 * s)) ∂ν

theorem secondMoment_integrand_le (hT : 0 < T) {s : ℝ} (hs : T ≤ s) (hs' : s ≤ 2 * T)
    (x : Plane) : |heatKernel s x * (‖x‖ ^ 2 / (2 * s))| ≤ 64 * heatKernel (8 * T) x := by
  have hs0 : 0 < s := by linarith
  have hp := heatKernel_pos' hs0 x
  rw [abs_of_nonneg (by positivity)]
  have h1 := sq_mul_heatKernel_le hs0 x
  have h2 := heatKernel_le_eight hT (by linarith : T / 2 ≤ 2 * s) (by linarith) x
  have e : heatKernel s x * (‖x‖ ^ 2 / (2 * s)) = s * (‖x‖ ^ 2 / (2 * s ^ 2) * heatKernel s x) := by
    field_simp
  rw [e]
  calc s * (‖x‖ ^ 2 / (2 * s ^ 2) * heatKernel s x) ≤ s * (4 / s * heatKernel (2 * s) x) :=
        mul_le_mul_of_nonneg_left h1 hs0.le
    _ = 4 * heatKernel (2 * s) x := by field_simp
    _ ≤ 4 * (16 * heatKernel (8 * T) x) := by linarith
    _ = 64 * heatKernel (8 * T) x := by ring

theorem integrable_secondMoment (hT : 0 < T) (hfin : heatMass (8 * T) ν 0 < ⊤) {s : ℝ}
    (hs : T ≤ s) (hs' : s ≤ 2 * T) :
    Integrable (fun x => heatKernel s x * (‖x‖ ^ 2 / (2 * s))) ν :=
  ((integrable_heatKernel (by linarith) hfin).const_mul 64).mono'
    ((continuous_heatKernel_space s).mul (by fun_prop)).aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact secondMoment_integrand_le hT hs hs' x)

theorem hasDerivAt_mass (hT : 0 < T) (hfin : heatMass (8 * T) ν 0 < ⊤) {s : ℝ}
    (hs : T ≤ s) (hs' : s ≤ 2 * T) :
    HasDerivAt (fun r => ∫ x, heatKernel r x ∂ν) (∫ x, heatTimeDeriv s x ∂ν) s := by
  have hU : Ioo (T / 2) (3 * T) ∈ 𝓝 s := Ioo_mem_nhds (by linarith) (by linarith)
  have hint8 := integrable_heatKernel (by linarith : (0 : ℝ) < 8 * T) hfin
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (bound := fun x => 192 / T * heatKernel (8 * T) x) hU ?_ ?_ ?_ ?_ (hint8.const_mul _) ?_).2
  · exact Eventually.of_forall fun r => (continuous_heatKernel_space r).aestronglyMeasurable
  · exact integrable_heatKernel (by linarith) (heatMass_lt_top_of hT hfin (by linarith)
      (by linarith))
  · exact ((continuous_heatKernel_space s).mul (by fun_prop)).aestronglyMeasurable
  · exact ae_of_all _ fun x r hr => by
      rw [Real.norm_eq_abs]; exact abs_heatTimeDeriv_le_eight hT hr.1.le hr.2.le x
  · exact ae_of_all _ fun x r hr => heat_hasDerivAt (by linarith [hr.1]) x

theorem mass_pos (hT : 0 < T) (hfin : heatMass (8 * T) ν 0 < ⊤) (hpos : 0 < heatMass T ν 0)
    {s : ℝ} (hs : T / 2 ≤ s) (hs' : s ≤ 8 * T) : 0 < ∫ x, heatKernel s x ∂ν := by
  have hlt := heatMass_lt_top_of hT hfin hs hs'
  have h := heatMass_pos_of_ne_zero (by linarith : 0 < s) (ne_zero_of_heatMass_pos hpos)
  rw [heatMass_eq_ofReal (by linarith) hlt, ENNReal.ofReal_pos] at h
  exact h

/-- **The spread of one measure** (Step 1 of Proposition 5.3): for `T > 0`, `∫ p_{8T} dν < ∞` and
`ν ≠ 0`, the integrand of `𝒩` at `s ∈ [T, 2T]` is `ofReal (G s)` for a function `G ≥ 0`
continuous on `[T, 2T]` with `∫_T^{2T} G = log 2 + F_{2T}(ν, 0) - F_T(ν, 0)`. -/
theorem spread_path (hT : 0 < T) (hfin : heatMass (8 * T) ν 0 < ⊤)
    (hpos : 0 < heatMass T ν 0) :
    ∃ G : ℝ → ℝ, ContinuousOn G (Icc T (2 * T)) ∧
      (∀ s ∈ Icc T (2 * T), 0 ≤ G s ∧
        (∫⁻ y, ENNReal.ofReal (‖y‖ ^ 2 / (2 * s)) ∂(measureMaximiser s ν 0)) /
          ENNReal.ofReal s = ENNReal.ofReal (G s)) ∧
      ∫ s in T..2 * T, G s = Real.log 2 + measureHeight (2 * T) ν 0 - measureHeight T ν 0 := by
  set M : ℝ → ℝ := fun r => ∫ x, heatKernel r x ∂ν with hM
  set B : ℝ → ℝ := secondMoment ν with hB
  have hint8 := integrable_heatKernel (by linarith : (0 : ℝ) < 8 * T) hfin
  have hMpos : ∀ s ∈ Icc T (2 * T), 0 < M s := fun s hs =>
    mass_pos hT hfin hpos (by linarith [hs.1]) (by linarith [hs.2])
  have hMcont : ContinuousOn M (Icc T (2 * T)) := fun s hs =>
    (hasDerivAt_mass hT hfin hs.1 hs.2).continuousAt.continuousWithinAt
  have hBcont : ContinuousOn B (Icc T (2 * T)) := by
    refine continuousOn_of_dominated (bound := fun x => 64 * heatKernel (8 * T) x)
      (fun s _ => ((continuous_heatKernel_space s).mul (by fun_prop)).aestronglyMeasurable)
      (fun s hs => ae_of_all _ fun x => by
        rw [Real.norm_eq_abs]; exact secondMoment_integrand_le hT hs.1 hs.2 x)
      (hint8.const_mul _) (ae_of_all _ fun x => ?_)
    intro s hs
    have hs0 : 0 < s := by linarith [hs.1]
    exact ((heat_hasDerivAt hs0 x).continuousAt.continuousWithinAt).mul
      (ContinuousAt.continuousWithinAt (by fun_prop (disch := positivity)))
  refine ⟨fun s => B s / M s / s, ?_, ?_, ?_⟩
  · refine (hBcont.div hMcont fun s hs => (hMpos s hs).ne').div continuousOn_id
      fun s hs => (show (0 : ℝ) < s by linarith [hs.1]).ne'
  · intro s hs
    have hs0 : 0 < s := by linarith [hs.1]
    have hMs := hMpos s hs
    have hlt := heatMass_lt_top_of hT hfin (s := s) (by linarith [hs.1]) (by linarith [hs.2])
    have hBnn : 0 ≤ B s := integral_nonneg fun x => by
      have := heatKernel_pos' hs0 x; positivity
    refine ⟨by positivity, ?_⟩
    rw [measureMaximiser, lintegral_smul_measure, smul_eq_mul,
      lintegral_withDensity_eq_lintegral_mul _
        (show Measurable (fun x : Plane => ENNReal.ofReal (heatKernel s (0 - x))) from
          ENNReal.measurable_ofReal.comp
            ((continuous_heatKernel_space _).comp (continuous_const.sub continuous_id)).measurable)
        (show Measurable (fun y : Plane => ENNReal.ofReal (‖y‖ ^ 2 / (2 * s))) from
          ENNReal.measurable_ofReal.comp
            (by fun_prop : Continuous fun y : Plane => ‖y‖ ^ 2 / (2 * s)).measurable)]
    have hprod : ∀ x : Plane, (((fun x => ENNReal.ofReal (heatKernel s (0 - x))) *
        fun y => ENNReal.ofReal (‖y‖ ^ 2 / (2 * s))) : Plane → ℝ≥0∞) x =
        ENNReal.ofReal (heatKernel s x * (‖x‖ ^ 2 / (2 * s))) := fun x => by
      simp only [Pi.mul_apply, heatKernel_zero_sub]
      rw [ENNReal.ofReal_mul (heatKernel_pos' hs0 x).le]
    simp_rw [hprod]
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_secondMoment hT hfin hs.1 hs.2)
      (ae_of_all _ fun x => by have := heatKernel_pos' hs0 x; positivity),
      heatMass_eq_ofReal hs0 hlt, ← ENNReal.ofReal_inv_of_pos hMs,
      ← ENNReal.ofReal_mul (inv_nonneg.2 hMs.le), ENNReal.ofReal_div_of_pos hs0]
    congr 1
    rw [hB, secondMoment, div_eq_mul_inv, mul_comm]
  · have hderiv : ∀ s ∈ uIcc T (2 * T), HasDerivAt (fun r => Real.log (M r) + Real.log r)
        (B s / M s / s) s := by
      intro s hs
      rw [uIcc_of_le (by linarith)] at hs
      have hs0 : 0 < s := by linarith [hs.1]
      have hMs := hMpos s hs
      have h1 := (hasDerivAt_mass hT hfin hs.1 hs.2).log hMs.ne'
      have h2 := Real.hasDerivAt_log hs0.ne'
      convert h1.add h2 using 1
      have hd : ∫ x, heatTimeDeriv s x ∂ν = B s / s - M s / s := by
        have e : ∀ x, heatTimeDeriv s x =
            heatKernel s x * (‖x‖ ^ 2 / (2 * s)) / s - heatKernel s x / s := fun x => by
          unfold heatTimeDeriv; field_simp
        simp_rw [e]
        rw [integral_sub ((integrable_secondMoment hT hfin hs.1 hs.2).div_const _)
          ((integrable_heatKernel hs0 (heatMass_lt_top_of hT hfin (by linarith [hs.1])
            (by linarith [hs.2]))).div_const _), integral_div, integral_div]
        rfl
      rw [hd]
      have hMs' : (∫ x, heatKernel s x ∂ν) ≠ 0 := hMs.ne'
      simp only [hM] at hMs' ⊢
      field_simp
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (ContinuousOn.intervalIntegrable ?_)]
    · have h2T : heatMass (2 * T) ν 0 < ⊤ := heatMass_lt_top_of hT hfin (by linarith)
        (by linarith)
      have h1T : heatMass T ν 0 < ⊤ := heatMass_lt_top_of hT hfin (by linarith) (by linarith)
      simp only [measureHeight, heatMass_eq_ofReal (by linarith) h2T,
        heatMass_eq_ofReal hT h1T]
      rw [ENNReal.toReal_ofReal (hMpos _ ⟨by linarith, le_rfl⟩).le,
        ENNReal.toReal_ofReal (hMpos _ ⟨le_rfl, by linarith⟩).le,
        Real.log_mul (by norm_num) hT.ne']
      simp only [hM]
      ring
    · rw [uIcc_of_le (by linarith)]
      refine (hBcont.div hMcont fun s hs => (hMpos s hs).ne').div continuousOn_id
        fun s hs => (show (0 : ℝ) < s by linarith [hs.1]).ne'

end Path

end KPZ.SHF.MeasurementsProof
