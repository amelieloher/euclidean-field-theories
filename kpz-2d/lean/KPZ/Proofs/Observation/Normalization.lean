module

public import KPZ.Defs.Observation.Measurements
import KPZ.Proofs.Observation.Law
import KPZ.Proofs.Sec05.Gauss.Lattice
import KPZ.Proofs.Foundations.Weight.Lattice
import KPZ.Proofs.Sec08.Resolvent.Mollifier
import KPZ.Proofs.Sec08.Resolvent.HeatKernel
import KPZ.Proofs.Sec08.Resolvent.HeatPeriodization
import Mathlib.MeasureTheory.Integral.Prod
import KPZ.Proofs.Common.Lattice

/-!
# Uniform bounds for the point-variance normalisation at a general law

The per-time bounds a t ≤ K_t(0) ≤ A for 0 ≤ t ≤ 1, uniform in d ≤ 1 and l ≥ 1, and from them
the bounds a c_ν ≤ b_ν ≤ A for every law ν of observation times in (0, 1]. The argument is that
of `KPZ.Foundations.pointVarianceNormalizationBounds` (Section 10.6 of the original paper), copied with β
replaced by ν; at ν = δ₁ it is the bound K_1(0) ≥ 1/C of paper 1, proof of Proposition 6.14
(`paper-weak/sections/06-expansion.tex:625`).
-/

open Filter MeasureTheory Set
open scoped ENNReal

namespace KPZ.Observation.Normalization



private noncomputable def heatUpper : ℝ :=
  32 * (1 / (4 * Real.pi * 32) + 1 / Real.sqrt (Real.pi * 32) + 1)

private noncomputable def heatLower : ℝ := Real.exp (-1 / 4) / (8 * Real.pi)

private theorem heatLower_pos : 0 < heatLower := by
  unfold heatLower
  positivity

private theorem heat_le_twice {s : ℝ} (hs : 2 ≤ s) (hs' : s ≤ 4) (x : Plane) :
    heatKernel s x ≤ 2 * heatKernel 4 x := by
  have hp : 0 < s := by linarith
  have h₁ : (2 * Real.pi * s)⁻¹ ≤ 2 * (2 * Real.pi * 4)⁻¹ := by
    calc
      _ ≤ (2 * Real.pi * 2)⁻¹ :=
        inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hs (by positivity))
      _ = _ := by ring
  have h₂ : Real.exp (-‖x‖ ^ 2 / (2 * s)) ≤ Real.exp (-‖x‖ ^ 2 / (2 * 4)) := by
    apply Real.exp_le_exp.mpr
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (mul_le_mul_of_nonneg_left hs' (by norm_num))
  unfold heatKernel
  rw [← mul_assoc]
  exact mul_le_mul h₁ h₂ (Real.exp_pos _).le (by positivity)

private theorem heat_four_scale (x : Plane) :
    heatKernel 4 x = 16 * heatKernel 64 ((4 : ℝ) • x) := by
  unfold heatKernel
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
  have he : -((4 : ℝ) * ‖x‖) ^ 2 / (2 * 64) = -‖x‖ ^ 2 / (2 * 4) := by ring
  rw [he, ← mul_assoc]
  ring

private theorem periodized_heat_bounds {l : ℝ≥0∞} (hl : 1 ≤ l)
    {s : ℝ} (hs : 2 ≤ s) (hs' : s ≤ 4) (x : Plane) :
    (‖x‖ ≤ 1 → heatLower ≤ periodize l (heatKernel s) x) ∧
      0 ≤ periodize l (heatKernel s) x ∧ periodize l (heatKernel s) x ≤ heatUpper := by
  let e := gaussLatticeDilation l (by norm_num : (0 : ℝ) < 4)
  have hl₄ : (4 : ℝ≥0∞) ≤ ENNReal.ofReal 4 * l := by
    norm_num
    simpa only [mul_one] using (show (4 : ℝ≥0∞) * 1 ≤ 4 * l by gcongr)
  obtain ⟨hsum, hb⟩ :=
    resolvent_shifted_heat_bounds hl₄ (by norm_num : (0 : ℝ) < 32) ((4 : ℝ) • x)
  norm_num only [show (2 : ℝ) * 32 = 64 by norm_num] at hsum hb
  have ht (β : lattice l) :
      heatKernel s (x - β) ≤ 32 * heatKernel 64 ((4 : ℝ) • x - (e β : Plane)) := by
    change _ ≤ 32 * heatKernel 64 ((4 : ℝ) • x - (4 : ℝ) • (β : Plane))
    rw [← smul_sub]
    calc
      _ ≤ 2 * heatKernel 4 (x - β) := heat_le_twice hs hs' _
      _ = _ := by rw [heat_four_scale, ← mul_assoc]; norm_num
  have hn (β : lattice l) : 0 ≤ heatKernel s (x - β) :=
    resolvent_heatKernel_nonneg (by linarith) _
  have hdom := (e.summable_iff.mpr hsum).mul_left (32 : ℝ)
  have hS := Summable.of_nonneg_of_le hn ht hdom
  refine ⟨fun hx => ?_, tsum_nonneg hn, ?_⟩
  · let β : lattice l := ⟨0, WeightAux.zero_mem_lattice l⟩
    refine le_trans ?_ (hS.le_tsum β fun i _ => hn i)
    change heatLower ≤ heatKernel s (x - 0)
    rw [sub_zero, heatLower, div_eq_inv_mul, heatKernel]
    apply mul_le_mul
    · apply inv_anti₀ (by positivity)
      have := mul_le_mul_of_nonneg_left hs' (show 0 ≤ 2 * Real.pi by positivity)
      convert this using 1
      ring
    · apply Real.exp_le_exp.mpr
      have hp : 0 < 2 * s := by linarith
      rw [le_div_iff₀ hp]
      nlinarith only [hs, pow_le_pow_left₀ (norm_nonneg _) hx 2]
    · positivity
    · positivity
  · unfold periodize
    refine (hS.tsum_le_tsum ht hdom).trans ?_
    rw [tsum_mul_left, e.tsum_eq (fun β => heatKernel 64 ((4 : ℝ) • x - β))]
    exact mul_le_mul_of_nonneg_left hb (by norm_num)

private theorem measurable_interval_from_zero {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (fun t => ∫ r in (0 : ℝ)..t, f r) := by
  have h₁ : Measurable (fun p : ℝ × ℝ => (Ioc 0 p.1).indicator f p.2) := by
    have hs : MeasurableSet {p : ℝ × ℝ | 0 < p.2 ∧ p.2 ≤ p.1} :=
      (measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd measurable_fst)
    exact (hf.comp measurable_snd).indicator hs
  have h₂ : Measurable (fun p : ℝ × ℝ => (Ioc p.1 0).indicator f p.2) := by
    have hs : MeasurableSet {p : ℝ × ℝ | p.1 < p.2 ∧ p.2 ≤ 0} :=
      (measurableSet_lt measurable_fst measurable_snd).inter
        (measurableSet_le measurable_snd measurable_const)
    exact (hf.comp measurable_snd).indicator hs
  have hi₁ := (h₁.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  have hi₂ := (h₂.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  convert hi₁.sub hi₂ using 1
  funext t
  change _ = (∫ r, (Ioc 0 t).indicator f r) - ∫ r, (Ioc t 0).indicator f r
  rw [integral_indicator measurableSet_Ioc, integral_indicator measurableSet_Ioc]
  rfl
/-- Per-time bounds on K_t(0): heatLower · t ≤ K_t(0) ≤ heatUpper for 0 ≤ t ≤ 1, uniformly in
0 < d ≤ 1 and l ≥ 1, and t ↦ K_t(0) is measurable. -/
public theorem linearSmoothedCovariance_bounds (η : Mollifier) :
    ∃ a A : ℝ, 0 < a ∧ 0 ≤ A ∧ ∀ (d : ℝ) (l : ℝ≥0∞), 0 < d → d ≤ 1 → 1 ≤ l →
      Measurable (fun t => linearSmoothedCovariance η d l t 0) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, a * t ≤ linearSmoothedCovariance η d l t 0 ∧
        linearSmoothedCovariance η d l t 0 ≤ A := by
  have hUp : 0 ≤ heatUpper := by unfold heatUpper; positivity
  refine ⟨heatLower, heatUpper, heatLower_pos, hUp, ?_⟩
  intro d l hd hd₁ hl
  let ρ := rescale d η.autocorr
  have hρn : ∀ x, 0 ≤ ρ x := resolvent_rescale_autocorr_nonneg η
  have hρc : Continuous ρ := resolvent_continuous_rescale_autocorr η d
  have hρv (x : Plane) (hx : 1 < ‖x‖) : ρ x = 0 :=
    resolvent_rescale_autocorr_vanishes η hd (by linarith)
  have hρi : Integrable ρ :=
    hρc.integrable_of_hasCompactSupport
      (HasCompactSupport.intro' (isCompact_closedBall 0 1) Metric.isClosed_closedBall
        (fun x hx => hρv x (by simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hx)))
  have hρm : (∫ x, ρ x) = 1 := by
    have he := ofReal_integral_eq_lintegral_ofReal hρi (ae_of_all _ hρn)
    rw [resolvent_lintegral_rescale_autocorr η hd, ← ENNReal.ofReal_one] at he
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hρn) zero_le_one).mp he
  let K := fun (r : ℝ) (x : Plane) => periodize l (heatKernel (2 * (1 + r))) (-x)
  have hKm : Measurable (Function.uncurry K) := by
    let : Countable (lattice l) := KPZ.countable_lattice l
    unfold K periodize
    apply Measurable.tsum
    intro β
    exact resolvent_measurable_heatKernel.comp
      ((measurable_const.mul (measurable_const.add measurable_fst)).prodMk
        (measurable_snd.neg.sub_const (β : Plane)))
  let F := fun r => ∫ x, ρ x * K r x
  have hFm : Measurable F :=
    (((hρc.measurable.comp measurable_snd).mul hKm).stronglyMeasurable.integral_prod_right'
      (ν := volume)).measurable
  have hF (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : heatLower ≤ F r ∧ F r ≤ heatUpper := by
    have hK (x : Plane) := periodized_heat_bounds hl
      (show 2 ≤ 2 * (1 + r) by linarith [hr.1])
      (show 2 * (1 + r) ≤ 4 by linarith [hr.2]) (-x)
    have hlow (x : Plane) : heatLower * ρ x ≤ ρ x * K r x := by
      by_cases hx : ‖x‖ ≤ 1
      · rw [mul_comm heatLower]
        exact mul_le_mul_of_nonneg_left ((hK x).1 (by rwa [norm_neg])) (hρn x)
      · rw [hρv x (lt_of_not_ge hx), mul_zero, zero_mul]
    have hu (x : Plane) : ρ x * K r x ≤ heatUpper * ρ x := by
      rw [mul_comm heatUpper]
      exact mul_le_mul_of_nonneg_left (hK x).2.2 (hρn x)
    have hi : Integrable (fun x => ρ x * K r x) := by
      refine (hρi.const_mul heatUpper).mono
        ((hρc.measurable.mul (hKm.of_uncurry_left (x := r))).aestronglyMeasurable) ?_
      exact ae_of_all _ fun x => (Real.norm_of_nonneg (mul_nonneg (hρn x) (hK x).2.1)).trans_le
        ((hu x).trans (le_abs_self _))
    have hlo := integral_mono (hρi.const_mul heatLower) hi hlow
    have hhi := integral_mono hi (hρi.const_mul heatUpper) hu
    simpa only [integral_const_mul, hρm, mul_one] using And.intro hlo hhi
  let L := fun t => linearSmoothedCovariance η d l t 0
  have hLdef (t : ℝ) : L t = ∫ r in (0 : ℝ)..t, F r := by
    simp only [L, linearSmoothedCovariance, F, K, ρ, zero_sub]
  have hLm : Measurable L := by
    rw [funext hLdef]
    exact measurable_interval_from_zero hFm
  refine ⟨hLm, fun t ht' => ?_⟩
  have ht₀ : 0 ≤ t := ht'.1
  have ht₁ : t ≤ 1 := ht'.2
  have he (r : ℝ) (hr : r ∈ Ioc 0 t) := hF r ⟨hr.1.le, hr.2.trans ht₁⟩
  have hi : IntegrableOn F (Ioc 0 t) := by
    refine (integrable_const heatUpper).mono hFm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    rw [Real.norm_of_nonneg (heatLower_pos.le.trans (he r hr).1), Real.norm_of_nonneg hUp]
    exact (he r hr).2
  have hlo := setIntegral_mono_on (integrable_const heatLower) hi measurableSet_Ioc
    (fun r hr => (he r hr).1)
  have hhi := setIntegral_mono_on hi (integrable_const heatUpper) measurableSet_Ioc
    (fun r hr => (he r hr).2)
  change heatLower * t ≤ L t ∧ L t ≤ heatUpper
  rw [hLdef, intervalIntegral.integral_of_le ht₀]
  simp only [setIntegral_const, measureReal_def, Real.volume_Ioc,
    ENNReal.toReal_ofReal ht₀, sub_zero, smul_eq_mul] at hlo hhi
  exact ⟨(mul_comm _ _).trans_le hlo,
    hhi.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right ht₁ hUp)⟩

/-- The point-variance normalisation at a law ν of observation times in (0, 1]:
a c_ν ≤ b_ν ≤ A, uniformly in 0 < d ≤ 1 and l ≥ 1, with a, A depending only on η. -/
public theorem pointVarianceNormalization_bounds (η : Mollifier) :
    ∃ a A : ℝ, 0 < a ∧ ∀ ν : Measure ℝ, IsObservationLaw 1 ν →
      ∀ (d : ℝ) (l : ℝ≥0∞), 0 < d → d ≤ 1 → 1 ≤ l →
        Integrable (fun t => linearSmoothedCovariance η d l t 0) ν ∧
        a * meanTime ν ≤ pointVarianceNormalization ν η d l ∧
        pointVarianceNormalization ν η d l ≤ A := by
  obtain ⟨a, A, ha, hA, hK⟩ := linearSmoothedCovariance_bounds η
  refine ⟨a, A, ha, fun ν hν d l hd hd₁ hl => ?_⟩
  let := hν.isProbabilityMeasure
  obtain ⟨hm, hb⟩ := hK d l hd hd₁ hl
  have hae := hν.ae_mem_Icc
  have hLi : Integrable (fun t => linearSmoothedCovariance η d l t 0) ν := by
    refine (integrable_const A).mono hm.aestronglyMeasurable ?_
    exact hae.mono fun t ht' => by
      rw [Real.norm_of_nonneg ((mul_nonneg ha.le ht'.1).trans (hb t ht').1),
        Real.norm_of_nonneg hA]
      exact (hb t ht').2
  refine ⟨hLi, ?_, ?_⟩
  · have h := integral_mono_ae (hν.integrable_id.const_mul a) hLi
      (hae.mono fun t ht' => (hb t ht').1)
    rwa [integral_const_mul] at h
  · have h := integral_mono_ae hLi (integrable_const A)
      (hae.mono fun t ht' => (hb t ht').2)
    rwa [integral_const, probReal_univ, one_smul] at h

end KPZ.Observation.Normalization
