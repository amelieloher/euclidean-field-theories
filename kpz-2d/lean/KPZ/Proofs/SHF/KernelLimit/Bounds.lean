module

public import KPZ.Statements.SHF.KernelLimit
public import KPZ.Statements.SHF.Setting
import KPZ.Statements.Sec08.Cuts
import KPZ.Proofs.Closed.RoughBounds
import KPZ.Proofs.Foundations.Measurability
import KPZ.Proofs.Foundations.TwoEnded.Convex
import Mathlib.Probability.IdentDistrib
import Mathlib.Algebra.Order.Group.Pointwise.Interval

/-!
# Lemma 2.3(a) of the SHF paper: the bounds on the gains of the mollified equation

Source: `paper-shf/sections/02-setting.tex:147-151` (Lemma 2.3(a) `l.limit`), proof at
`02-setting.tex:158`: "By Lemma 2.1 with `R = √b`, the gain `G^b_{s,t}(x,y)` has the law of the
gain `G^1_{s/b,t/b}(x/√b,y/√b)` for parameters that satisfy (e.window.one) with
`V' = max(V,1) + (4π)⁻¹ log_+ b`. The two bounds are [ALstrong, Lemma 4.5] over the time
`(t-s)/b ≥ 2`."

The change of unit is `Units.partMass.Stmt` (Lemma 2.1), taken as a hypothesis
(`kernelLimit_partBounds_of`); [ALstrong, Lemma 4.5] is `KPZ.RoughBounds.Stmt` (original paper,
Lemma 8.6), proved as `KPZ.roughBounds`. The gain `G^1` of the new parameters is the two-ended
height `KPZ.twoEndedHeight` almost surely (`Foundations.TwoEndedConvex`).
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.SHF

/-- `s + 2b ≤ t` gives `s/b + 2 ≤ t/b`. -/
public theorem div_add_two_le {b s t : ℝ} (hb : 0 < b) (hst : s + 2 * b ≤ t) :
    s / b + 2 ≤ t / b := by
  rw [← sub_nonneg, show t / b - (s / b + 2) = (t - (s + 2 * b)) / b by field_simp]
  exact div_nonneg (by linarith) hb.le

/-- The window of the gains in the unit `√b`: for `ε = e^{-2π/v}`, `0 < v ≤ V`, `0 < b ≤ B`,
the parameters `(ε/√b, v)` lie in `𝔉(max(V,1) + (4π)⁻¹ log B)`. -/
public theorem window_refCutoff_div_sqrt {V B v b : ℝ} (hB : 1 ≤ B) (hv : 0 < v) (hvV : v ≤ V)
    (hb : 0 < b) (hbB : b ≤ B) :
    Window (max V 1 + (4 * Real.pi)⁻¹ * Real.log B) (refCutoff v / Real.sqrt b) v where
  d_pos := div_pos (Real.exp_pos _) (Real.sqrt_pos.mpr hb)
  v_pos := hv
  v_le := by
    have : 0 ≤ (4 * Real.pi)⁻¹ * Real.log B :=
      mul_nonneg (inv_nonneg.mpr (by positivity)) (Real.log_nonneg hB)
    linarith [le_max_left V 1]
  log_le := by
    have hsq : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
    have hlog : Real.log (1 / (refCutoff v / Real.sqrt b)) = Real.log b / 2 + 2 * Real.pi / v := by
      rw [one_div_div, refCutoff, Real.log_div hsq.ne' (Real.exp_pos _).ne', Real.log_sqrt hb.le,
        Real.log_exp]
      ring
    have hπ : 0 < Real.pi := Real.pi_pos
    have hkey : (2 * Real.pi)⁻¹ * (Real.log b / 2 + 2 * Real.pi / v) =
        (4 * Real.pi)⁻¹ * Real.log b + 1 / v := by
      field_simp
      ring
    have hlb : (4 * Real.pi)⁻¹ * Real.log b ≤ (4 * Real.pi)⁻¹ * Real.log B :=
      mul_le_mul_of_nonneg_left (Real.log_le_log hb hbB) (inv_nonneg.mpr (by positivity))
    rw [hlog, hkey]
    linarith [le_max_right V 1]

/-- The mass of the gain `G^b_{s,t}(x,y)` has the law of the two-ended mass of the parameters
`(ε/√b, v)` at `(s/b, t/b, x/√b, y/√b)` (Lemma 2.1 with `R = √b`). -/
public theorem identDistrib_mass_twoEndedMass (hU : Units.partMass.Stmt) (η : Mollifier)
    {ε v b : ℝ} (hε : 0 < ε) (hv : 0 < v) (hb : 0 < b)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace ⊤ → Ω → ℝ} (hξ : IsRegularWhiteNoise ⊤ ξ P) {s t : ℝ} (hst : s + 2 * b ≤ t)
    (x y : Plane) :
    IdentDistrib
      (mass η ε v ξ (Set.Icc (s + b) (t - b)) s t (Kernel.const Ω (Measure.dirac (x, y))))
      (twoEndedMass η (ε / Real.sqrt b) v ξ (s / b) (t / b) ((Real.sqrt b)⁻¹ • x)
        ((Real.sqrt b)⁻¹ • y)) P P := by
  set R := Real.sqrt b with hRdef
  have hR : 0 < R := Real.sqrt_pos.mpr hb
  have hR2 : R ^ 2 = b := Real.sq_sqrt hb.le
  have hst' : s < t := by linarith
  have hst'' : s / b + 2 ≤ t / b := div_add_two_le hb hst
  have htop : (⊤ : ℝ≥0∞) / ENNReal.ofReal R = ⊤ := ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top
  have hlaw := hU η ε v R hε hv hR ⊤ Ω Ω P P ξ
  rw [htop] at hlaw
  have hlaw := hlaw ξ hξ hξ
  have hI : IsActiveSet (Set.Icc (s / b + 1) (t / b - 1)) :=
    ⟨{Set.Icc (s / b + 1) (t / b - 1)}, by simp [Set.ordConnected_Icc, Metric.isBounded_Icc],
      by simp⟩
  have h1 := hlaw 1 fun _ => (⟨_, hI⟩, s / b, t / b, R⁻¹ • x, R⁻¹ • y)
  -- rewrite the first family
  have himage : (fun u => R ^ 2 * u) '' Set.Icc (s / b + 1) (t / b - 1) =
      Set.Icc (s + b) (t - b) := by
    rw [Set.image_mul_left_Icc (by positivity) (by linarith), hR2]
    congr 1 <;> field_simp
  have hs : R ^ 2 * (s / b) = s := by rw [hR2]; field_simp
  have ht : R ^ 2 * (t / b) = t := by rw [hR2]; field_simp
  have hx : R • R⁻¹ • x = x := smul_inv_smul₀ hR.ne' x
  have hy : R • R⁻¹ • y = y := smul_inv_smul₀ hR.ne' y
  simp only [himage, hs, ht, hx, hy] at h1
  -- measurability
  have hm := (Foundations.measurability η ε v ⊤ hε hv.le le_top Ω P ξ hξ.toIsWhiteNoise s t hst').2
    (Set.Icc (s + b) (t - b)) measurableSet_Icc
  have hm₁ := (hm.2.2 (Measure.dirac (x, y)) inferInstance).1
  have hm' := (Foundations.measurability η (ε / R) v ⊤ (div_pos hε hR) hv.le le_top Ω P ξ
    hξ.toIsWhiteNoise (s / b) (t / b) (by linarith)).2
    (Set.Icc (s / b + 1) (t / b - 1)) measurableSet_Icc
  have hm₂ := (hm'.2.2 (Measure.dirac (R⁻¹ • x, R⁻¹ • y)) inferInstance).1
  refine ⟨hm₁.aemeasurable, hm₂.aemeasurable, ?_⟩
  have he : ∀ {f : Ω → ℝ≥0∞}, Measurable f →
      P.map f = (P.map fun ω (_ : Fin 1) => f ω).map (fun g => g 0) := by
    intro f hf
    rw [Measure.map_map (measurable_pi_apply 0) (measurable_pi_iff.mpr fun _ => hf)]
    rfl
  rw [he hm₁, h1]
  exact (he hm₂).symm

/-- `G^b_{s,t}(x,y)` has the law of the two-ended height of the parameters `(ε/√b, v)` at
`(s/b, t/b, x/√b, y/√b)`. -/
public theorem identDistrib_smoothedGain (hU : Units.partMass.Stmt) (η : Mollifier)
    {v b : ℝ} (hv : 0 < v) (hb : 0 < b)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace ⊤ → Ω → ℝ} (hξ : IsRegularWhiteNoise ⊤ ξ P) {s t : ℝ} (hst : s + 2 * b ≤ t)
    (x y : Plane) :
    IdentDistrib (smoothedGain η (refCutoff v) v ξ b s t x y)
      (twoEndedHeight η (refCutoff v / Real.sqrt b) v ξ (s / b) (t / b) ((Real.sqrt b)⁻¹ • x)
        ((Real.sqrt b)⁻¹ • y)) P P := by
  have hε : 0 < refCutoff v := Real.exp_pos _
  have hR : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  have hst'' : s / b + 2 ≤ t / b := div_add_two_le hb hst
  have hlog : Measurable fun m : ℝ≥0∞ => Real.log m.toReal :=
    Real.measurable_log.comp ENNReal.measurable_toReal
  have h₁ := (identDistrib_mass_twoEndedMass hU η hε hv hb hξ hst x y).comp hlog
  refine h₁.trans (IdentDistrib.of_ae_eq h₁.aemeasurable_snd ?_)
  have hc := (Foundations.twoEndedConvex η (refCutoff v / Real.sqrt b) v ⊤ (div_pos hε hR)
    hv.le le_top Ω P ξ hξ.toIsWhiteNoise (s / b) (t / b) hst'').1
  filter_upwards [hc] with ω hω
  simp only [Function.comp_apply, hω, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]

/-- **Lemma 2.3(a)**, given the change of unit (Lemma 2.1, `Units.partMass.Stmt`). -/
public theorem kernelLimit_partBounds_of (hU : Units.partMass.Stmt) :
    KernelLimit.partBounds.Stmt := by
  intro η V B hV hB
  set C₀ := max V 1 + (4 * Real.pi)⁻¹ * Real.log B with hC₀
  have hC₀1 : 1 ≤ C₀ := by
    have : 0 ≤ (4 * Real.pi)⁻¹ * Real.log B :=
      mul_nonneg (inv_nonneg.mpr (by positivity)) (Real.log_nonneg hB)
    linarith [le_max_right V 1]
  obtain ⟨C, Cp, hC, hCp, hrough⟩ := KPZ.roughBounds η C₀ hC₀1
  refine ⟨C, hC, Cp, hCp, ?_⟩
  intro Ω _ P _ ξ hξ v b s t hv hvV hb hbB hst x y
  have hst'' : s / b + 2 ≤ t / b := div_add_two_le hb hst
  have hid := identDistrib_smoothedGain hU η hv hb hξ hst x y
  obtain ⟨hlow, hup, hp⟩ := hrough (refCutoff v / Real.sqrt b) v
    (window_refCutoff_div_sqrt hB hv hvV hb hbB) ⊤ le_top le_top Ω P ξ hξ (s / b) (t / b) hst''
    ((Real.sqrt b)⁻¹ • x) ((Real.sqrt b)⁻¹ • y)
  have hdiff : t / b - s / b = (t - s) / b := by ring
  rw [hdiff] at hlow hp
  intro G
  have hmean : ∫ ω, G ω ∂P = ∫ ω, twoEndedHeight η (refCutoff v / Real.sqrt b) v ξ (s / b)
      (t / b) ((Real.sqrt b)⁻¹ • x) ((Real.sqrt b)⁻¹ • y) ω ∂P := hid.integral_eq
  refine ⟨hmean ▸ hup, hmean ▸ hlow, fun p hp1 => ?_⟩
  have hc := hid.comp (measurable_id.sub_const (∫ ω, G ω ∂P))
  calc eLpNorm (fun ω => G ω - ∫ ω', G ω' ∂P) (ENNReal.ofReal p) P
      = eLpNorm ((fun r => id r - ∫ ω', G ω' ∂P) ∘ twoEndedHeight η (refCutoff v / Real.sqrt b)
          v ξ (s / b) (t / b) ((Real.sqrt b)⁻¹ • x) ((Real.sqrt b)⁻¹ • y))
          (ENNReal.ofReal p) P := hc.eLpNorm_eq _
    _ ≤ _ := by
      rw [hmean]
      exact hp p hp1

end KPZ.SHF
